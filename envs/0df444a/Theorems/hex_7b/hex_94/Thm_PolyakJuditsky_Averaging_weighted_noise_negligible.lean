-- Prove2me | Theorems.hex_7b.hex_94.Thm_PolyakJuditsky_Averaging_weighted_noise_negligible
-- name    : PolyakJuditsky.Averaging.weighted_noise_negligible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:17.066691+00:00
-- url     : https://prove2.me/theorems/7b94c65d-54f6-5920-ac2c-7812ac99918f
-- title:
--   $\frac1{\sqrt t}\sum_{j<t}w_j^t\xi_j\to0$ in probability
-- statement:
--   Let $(\xi_t)_{t\ge1}$ be an adapted, square-integrable $\mathbb R^N$-valued martingale difference sequence with $\sup_t E(|\xi_t|^2\mid\mathcal F_{t-1})<\infty$ almost surely. Let $w_j^t$ ($1\le j<t$) be deterministic matrices with $\|w_j^t\|\le K$ and $\frac1t\sum_{j=1}^{t-1}\|w_j^t\|\to0$. Then
--
--   $$\frac1{\sqrt t}\sum_{j=1}^{t-1}w_j^t\,\xi_j\to0\quad\text{in probability.}$$
--
--   This is the step of the proof of Theorem 1 (p. 847) that disposes of the third term of representation (A9).
-- source:
--   B. T. Polyak, A. B. Juditsky, Acceleration of stochastic approximation by averaging, SIAM J. Control Optim. 30(4) (1992) 838-855, https://doi.org/10.1137/0330046, proof of Theorem 1, p. 847

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
namespace PolyakJuditsky.Averaging

theorem weighted_noise_negligible {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (hadapt : Adapted ℱ ξ) (hL2 : ∀ t, MemLp (ξ t) 2 P)
    (hmds : ∀ t, P[ξ (t + 1) | ℱ t] =ᵐ[P] 0)
    (hbdd : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ t, P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω ≤ M)
    (W : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ) (K : ℝ)
    (hW : ∀ j t, 1 ≤ j → j < t → matNorm (W j t) ≤ K)
    (hWavg : Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * ∑ j ∈ Finset.Ico 1 t, matNorm (W j t))
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun (t : ℕ) (ω : Ω) => (Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply (W j t) (ξ j ω))
      atTop (fun _ => 0) := by sorry

end PolyakJuditsky.Averaging
