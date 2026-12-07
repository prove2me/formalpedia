-- Prove2me | Theorems.hex_9f.hex_12.Thm_BosonicChannelCLT_Main_dephasing_counterexample
-- name    : BosonicChannelCLT.Main.dephasing_counterexample
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:07.414061+00:00
-- url     : https://prove2.me/theorems/9f12246d-8424-5566-9af4-6480d90fee96
-- title:
--   Dephasing example — Corollary 3 fails without linearity (corrected: Gaussification includes a phase rotation)
-- statement:
--   For a probability density $p$ on $[0,2\pi]$, let $\mathcal N_p(T)=\int_0^{2\pi}e^{i\theta a^\dagger a}Te^{-i\theta a^\dagger a}p(\theta)\,d\theta$ be the bosonic dephasing channel and $\Phi_p(k)=\int_0^{2\pi}e^{i\theta k}p(\theta)\,d\theta$.
--
--   1. For every such $p$:
--      - $\mathcal N_p(|n\rangle\langle m|)=\Phi_p(n-m)|n\rangle\langle m|$;
--      - $\mathcal N_p$ satisfies the hypotheses of Theorem 1;
--      - the matrices of Eq. (13) are
--   $$X=|\Phi_p(1)|\,R\big(\arg\Phi_p(1)\big),\qquad Y=\big(1-|\Phi_p(1)|^2\big)I .$$
--        This is a pure-loss channel of transmissivity $\lambda=|\Phi_p(1)|^2$ followed by a phase rotation.
--   2. There are a density $p$, an energy $E\ge0$ and the Gaussification $\mathcal N_G$ of $\mathcal N_p$ such that the quantum capacity of $\mathcal N_p$ at every energy is strictly below that of $\mathcal N_G$ at energy $E$:
--   $$\sup_{E'\ge0}C_Q(\mathcal N_p,E')<C_Q(\mathcal N_G,E),$$
--      stated as $\sup_{E'\ge0}\limsup_n\frac1n\tilde Q(\mathcal N_p^{\otimes n},nE')<\liminf_n\frac1n\tilde Q(\mathcal N_G^{\otimes n},nE)$. In particular the unconstrained capacity $Q(\mathcal N_p)=\sup_{E'}C_Q(\mathcal N_p,E')$ is strictly smaller than $Q(\mathcal N_G)$, and $C_Q(\mathcal N_p,E)<C_Q(\mathcal N_G,E)$.
--
--   So the lower bound of Corollary 3 fails for this non-linear channel.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - correction: the Gaussification of N_p is the pure-loss channel with √λ = |Φ_p(1)| → X = |Φ_p(1)| R(arg Φ_p(1)), Y = (1 − |Φ_p(1)|²) I: pure loss of transmissivity |Φ_p(1)|² followed by a phase rotation; reason: Eq. (13) with N_p(|1⟩⟨0|) = Φ_p(1)|1⟩⟨0| gives this X; it is the pure-loss matrix only when Φ_p(1) ≥ 0 (e.g. p uniform on a short interval centred at θ₀ ∈ (0, π) has arg Φ_p(1) = θ₀ ≠ 0); the rotation is a Gaussian unitary and leaves capacities unchanged
--   - reading: the quantum capacity of N_p is strictly smaller than that of its Gaussification (unconstrained capacities, log(2π) − h(p) and max{0, log(λ/(1−λ))}), so (16) fails → sup over E' ≥ 0 of the energy-constrained capacity of N_p is strictly smaller than the energy-constrained capacity of N_G at some E ≥ 0; reason: the unconstrained capacity is read as sup_E C_Q(·, E); the Lean inequality implies both Q(N_p) < Q(N_G) and the failure of (16) at E
--   - generalization: C_Q(N_p) < C_Q(Gaussification) → limsup for N_p < liminf for N_G; reason: implies the strict inequality of the limits, which exist by superadditivity
--   - reading: N_p has a Gaussification (Theorem 1 applied implicitly) → explicit conclusion CLTHypotheses (dephase p); reason: the paper applies Eq. (13) to N_p
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Energy-constrained quantum capacity, p. 6

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
import Definitions.hex_ff.hex_d3.Def_BosonicChannelCLT_Main_Capacity
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Dephasing counterexample** (arXiv:2605.16782v1, Energy-constrained quantum capacity, p. 6;
corrected). For every probability density `p` on `[0, 2π]`, the bosonic dephasing channel `N_p`
satisfies `N_p(|n⟩⟨m|) = Φ_p(n − m)|n⟩⟨m|`, satisfies the hypotheses of Theorem 1, and its
Gaussification (Eq. (13)) has `X = |Φ_p(1)| R(arg Φ_p(1))`, `Y = (1 − |Φ_p(1)|²) I` (a pure-loss
channel of transmissivity `|Φ_p(1)|²` followed by a phase rotation). Moreover there are a density
`p` and an energy `E ≥ 0` such that the quantum capacity of `N_p` at every energy (hence its
unconstrained capacity `sup_{E'} C_Q(N_p, E')`) is strictly smaller than the capacity of its
Gaussification at energy `E`; in particular `C_Q(N_p, E) < C_Q(N_G, E)`, so the bound of
Corollary 3 fails for this non-linear channel. -/
theorem dephasing_counterexample :
    (∀ p : ℝ → ℝ, IsPhaseDensity p →
      (∀ n m : ℕ, dephase p (ketBra n m) = dephChar p ((n : ℤ) - m) • ketBra n m) ∧
      CLTHypotheses (dephase p) ∧
      gaussX (dephase p) = ‖dephChar p 1‖ • rot (Complex.arg (dephChar p 1)) ∧
      gaussY (dephase p) = (1 - ‖dephChar p 1‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∃ p : ℝ → ℝ, IsPhaseDensity p ∧ ∃ E : ℝ, 0 ≤ E ∧
      ∃ NG : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ,
        IsGaussianChannelWith (gaussX (dephase p)) (gaussY (dephase p)) NG ∧
        (⨆ (E' : ℝ) (_ : 0 ≤ E'), capUpper (dephase p) E') < capLower NG E := by sorry

end BosonicChannelCLT.Main
