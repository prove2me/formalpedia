-- Prove2me | Theorems.hex_63.hex_77.Thm_BosonicChannelCLT_Main_theorem_1
-- name    : BosonicChannelCLT.Main.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:20.839802+00:00
-- url     : https://prove2.me/theorems/6377c0e6-b797-542a-b123-29b4f46424c1
-- title:
--   Theorem 1 — central limit theorem for bosonic quantum channels
-- statement:
--   Let $\mathcal N$ be a single-mode bosonic quantum channel satisfying three conditions: it is centered, i.e. $\mathcal N(|0\rangle\langle0|)$ has zero first moments; the state $\mathcal N(|0\rangle\langle0|)$ has a finite second-order moment, $\operatorname{Tr}[\mathcal N(|0\rangle\langle0|)a^\dagger a]<\infty$; and $\mathcal N(|1\rangle\langle0|)$ has a finite first-order moment. Let
--   $$X=\tfrac1{\sqrt2}\big[\operatorname{Tr}(R_j\,\mathcal N(E_k))\big]_{j,k=1,2},\qquad Y=V-XX^\top\qquad(\text{Eq. (13)}),$$
--   where $E_1=|0\rangle\langle1|+|1\rangle\langle0|$, $E_2=-i|0\rangle\langle1|+i|1\rangle\langle0|$, $R=(x,p)^\top$ and $V$ is the covariance matrix of $\mathcal N(|0\rangle\langle0|)$.
--
--   Then there is a channel $\mathcal N_G$, the centered Gaussian channel with matrices $X$ and $Y$, and for every trace-class operator $T$, in particular every state,
--   $$\big\|\mathcal N^{\boxplus n}(T)-\mathcal N_G(T)\big\|_1\longrightarrow0\qquad(n\to\infty).$$
--
--   This is the channel analogue of the central limit theorem. Its special cases are the classical CLT (additive-noise channels) and the Cushen–Hudson quantum CLT (replacement channels).
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
--   - generalization: convergence for every single-mode state ρ → convergence for every trace-class T; reason: every state is trace class
--   - reading: lim_{n→∞} N^{⊞n}(ρ) → N_G(ρ), in trace norm → ‖N^{⊞n}(T) − N_G(T)‖₁ → 0; reason: the printed formula doubles 'lim' and '→'
--   - reading: N(|1⟩⟨0|) has a finite first-order moment (moments are defined only for states) → N(|1⟩⟨0|) = T₀ + iT₁ − T₂ − iT₃ with positive trace-class T_k, M₁(T_k) < ∞; reason: equals M₁ < ∞ for positive operators; implied by finiteness on the Jordan parts; it is what the proof uses (Eq. (31))
--   - reading: N_G a Gaussian bosonic channel whose matrices X, Y are given by (13) → a channel G with χ_{G(T)}(z) = χ_T(z')exp(−¼ξ(z)ᵀYξ(z)), ξ(z') = Xᵀξ(z), for every trace-class T; reason: the action (5) on Gaussian states, which determines the channel; existence is part of the conclusion and no physicality inequality is assumed
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Theorem 1, p. 4 (proof pp. 7–8)

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Theorem 1** (arXiv:2605.16782v1, Theorem 1, p. 4; CLT for bosonic quantum channels).
Let `N` be a single-mode channel such that `N(|0⟩⟨0|)` is centered with finite second-order moment
and `N(|1⟩⟨0|)` has a finite first-order moment. Then there is a channel `G` which is the centered
Gaussian channel with the matrices `X`, `Y` of Eq. (13), and `N^{⊞n}(T) → G(T)` in trace norm for
every trace-class `T` (in particular for every state). -/
theorem theorem_1 (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (hN : IsChannel N)
    (hcent : IsCentered (N vac)) (h2 : moment 2 (N vac) < ∞)
    (h1 : HasFiniteFirstMoment (N (ketBra 1 0))) :
    ∃ G : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ, IsGaussianChannelWith (gaussX N) (gaussY N) G ∧
      ∀ T : Matrix ℕ ℕ ℂ, IsTraceClass T →
        Tendsto (fun n : ℕ => traceNorm (symConv N n T - G T)) atTop (𝓝 0) := by sorry

end BosonicChannelCLT.Main
