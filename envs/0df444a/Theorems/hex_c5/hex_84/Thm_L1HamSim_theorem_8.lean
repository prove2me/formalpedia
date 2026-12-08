-- Prove2me | Theorems.hex_c5.hex_84.Thm_L1HamSim_theorem_8
-- name    : L1HamSim.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:48.612397+00:00
-- url     : https://prove2.me/theorems/c584a27e-cd76-5b2c-a1f5-52447a5be398
-- title:
--   Theorem 8 (universality of continuous qDRIFT): a piecewise-continuous $G$ with $\|G\|_{\infty,1}=\|H\|_{\infty,1,1}$, $\int G=\sum_l\int H_l$ and the same sampled channel
-- statement:
--   Let $t>0$ and $H(\tau)=\sum_{l=1}^LH_l(\tau)$, $0\le\tau\le t$, nonzero everywhere, where each $H_l$ is Hermitian-valued, continuous and nonzero everywhere on $[0,t]$, and let $p_l(\tau)=\|H_l(\tau)\|_\infty/\|H\|_{\infty,1,1}$. Then there is a time-dependent Hamiltonian $G(\tau)$, $0\le\tau\le t$ (Hermitian-valued, nonzero everywhere, Bochner-integrable, with finitely many discontinuities) such that
--
--   1. $\|G\|_{\infty,1}=\int_0^t\|G(\tau)\|_\infty d\tau=\|H\|_{\infty,1,1}$;
--   2. $\int_0^tG(\tau)d\tau=\sum_{l=1}^L\int_0^tH_l(\tau)d\tau$;
--   3. for every matrix $\rho$, with $q(\tau)=\|G(\tau)\|_\infty/\|G\|_{\infty,1}$,
--   $$\int_0^td\tau\,q(\tau)e^{-iG(\tau)/q(\tau)}\rho\,e^{iG(\tau)/q(\tau)}=\sum_{l=1}^L\int_0^td\tau\,p_l(\tau)e^{-iH_l(\tau)/p_l(\tau)}\rho\,e^{iH_l(\tau)/p_l(\tau)}.$$
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: H(τ) = Σ_{l=1}^L H_l(τ) defined for 0 ≤ τ ≤ t, each H_l Hermitian-valued (LC model, Eq. (21)) → Hs : Fin L → ℝ → Mat n, H = fun τ => Σ_l Hs l τ, each Hs l τ Hermitian for τ ∈ [0,t]; reason: same family; values outside [0,t] are never used; L ≥ 1 and n ≥ 1 follow from 'H nonzero everywhere' with t > 0
--   - reading: t unconstrained ('defined for 0 ≤ τ ≤ t') → 0 < t; reason: at t = 0, ‖H‖_{∞,1} = 0, p(τ) = 0/0 is undefined, and an integral over [0,0] makes the qDRIFT channel the zero map, so the printed bound would compare the identity channel with 0; 'p(τ) is a probability density' (p. 14) presupposes a nondegenerate interval
--   - encoding: a time-dependent Hamiltonian G(τ) defined for 0 ≤ τ ≤ t with finitely many discontinuities → G : ℝ → Mat n, Hermitian on [0,t], PiecewiseContinuousOn G 0 t, IntervalIntegrable G on [0,t]; reason: a Hamiltonian is Hermitian; ‖G‖_{∞,1} and ∫G are finite in the statement, i.e. G is integrable (the paper's G (80) is bounded); integrability also rules out junk zero values of the Lean integrals
--   - generalization: no claim that G is nonzero → additionally G τ ≠ 0 for τ ∈ [0,t]; reason: a stronger conclusion that implies the printed one; it holds for the construction (80) (each piece is a nonzero H_l divided by a positive constant) and lets Theorems 5 and 7 apply to G, as the proof of Theorem 5′ does
--   - encoding: statement 3 for the state ρ → ∀ ρ : Mat n, qdriftChannel G t 0 ρ = lcChannel Hs t 0 ρ; reason: an identity of linear maps, so for every matrix ρ
--   - encoding: ‖H‖_{∞,1,1} = ∫_0^t dτ Σ_l ‖H_l(τ)‖_∞ (Section 2.2) → ∫ τ in 0..t, Σ_l specNorm (Hs l τ); reason: same quantity; the integrand is continuous on [0,t]
-- source:
--   arXiv:1906.07115v2, Theorem 8, p. 19

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace L1HamSim

open MeasureTheory

/-- Theorem 8 (Universality of continuous qDRIFT), arXiv:1906.07115v2, pp. 19-20. Let `t > 0`,
`H(τ) = Σ_{l=1}^L H_l(τ)`, `0 ≤ τ ≤ t`, nonzero everywhere, each `H_l` Hermitian, continuous and
nonzero everywhere, and `p_l(τ) = ‖H_l(τ)‖_∞ / ‖H‖_{∞,1,1}`. Then there is a Hamiltonian `G(τ)`,
`0 ≤ τ ≤ t`, with finitely many discontinuities (here also nonzero everywhere and
Bochner-integrable) such that
1. `‖G‖_{∞,1} = ‖H‖_{∞,1,1}`;
2. `∫_0^t G = Σ_l ∫_0^t H_l`;
3. for every `ρ`, `∫_0^t dτ q(τ) e^{−iG(τ)/q(τ)} ρ e^{iG(τ)/q(τ)} =
   Σ_l ∫_0^t dτ p_l(τ) e^{−iH_l(τ)/p_l(τ)} ρ e^{iH_l(τ)/p_l(τ)}`, `q(τ) = ‖G(τ)‖_∞ / ‖G‖_{∞,1}`. -/
theorem theorem_8 {n L : ℕ} (Hs : Fin L → ℝ → Mat n) (t : ℝ) (ht : 0 < t)
    (hcont : ∀ l, ContinuousOn (Hs l) (Set.Icc 0 t))
    (hHerm : ∀ l, ∀ τ ∈ Set.Icc 0 t, (Hs l τ).IsHermitian)
    (hne : ∀ l, ∀ τ ∈ Set.Icc 0 t, Hs l τ ≠ 0)
    (hHne : ∀ τ ∈ Set.Icc 0 t, ∑ l, Hs l τ ≠ 0) :
    ∃ G : ℝ → Mat n,
      (∀ τ ∈ Set.Icc 0 t, (G τ).IsHermitian ∧ G τ ≠ 0) ∧
      PiecewiseContinuousOn G 0 t ∧
      IntervalIntegrable G volume 0 t ∧
      (∫ τ in (0 : ℝ)..t, specNorm (G τ)) = ∫ τ in (0 : ℝ)..t, ∑ l, specNorm (Hs l τ) ∧
      (∫ τ in (0 : ℝ)..t, G τ) = ∑ l, ∫ τ in (0 : ℝ)..t, Hs l τ ∧
      ∀ ρ : Mat n, qdriftChannel G t 0 ρ = lcChannel Hs t 0 ρ := by sorry

end L1HamSim
