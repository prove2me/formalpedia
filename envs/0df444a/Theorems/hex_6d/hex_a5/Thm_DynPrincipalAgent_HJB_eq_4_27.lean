-- Prove2me | Theorems.hex_6d.hex_a5.Thm_DynPrincipalAgent_HJB_eq_4_27
-- name    : DynPrincipalAgent.HJB.eq_4_27
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:14:50.533617+00:00
-- url     : https://prove2.me/theorems/6da57dc4-987e-57a7-b409-596d01b72987
-- title:
--   (4.27): $|\hat X^x_s-X^x_s|\le 2T\rho(\delta)$ under a time shift of the coefficients
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$, a start $(t,x)$, a shift $\delta\ge0$ and a path $\omega$. Let $X$ be the forward utility (2.14),
--   $$
--   X_s=x-\int_t^s\big[f(\theta;r,\eta_r)+H(\theta;r,Z_r)\big]dr+\int_t^sZ_r\,dB_r .
--   $$
--   Let $\hat X$ be the same process with the coefficients shifted in time by $\delta$, as in (4.23):
--   $$
--   \hat X_s=x-\int_t^s\big[f(\theta;r+\delta,\eta_r)+H(\theta;r+\delta,Z_r)\big]dr+\int_t^sZ_r\,dB_r .
--   $$
--   If $\eta_r\le C_0$ on $[t,s]$, $s+\delta\le T$, and both drifts are integrable on $[t,s]$, then
--   $$
--   |\hat X_s-X_s|\le2(s-t)\,\rho(\delta)\le2T\rho(\delta).
--   $$
--
--   This is (4.27) in Step 3 of the proof of Proposition 4.2 (ii). It is used there to show that the time-shifted contract started from $x+\delta'$, with $\delta'=\Lambda_1\delta+2T\rho(\delta)$, keeps the agent above the lower barrier.
--
--   **Formalization Note** The stochastic integral is a fixed continuous version $J$, so $\int_t^sZ\,dB=J_s-J_t$, and the statement is pathwise. Both processes use the same $J$, as in the paper, where the shift acts only on the coefficients.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 3, p. 25, (4.23) and (4.27): "by Assumption 2.2 (iii) and (2.12), one can easily see that |X̂^x_s − X^x_s| ≤ 2Tρ(δ), 0 ≤ s ≤ T − δ"; H as in (2.11)-(2.12), p. 9.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem eq_4_27 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} (t : ℝ≥0) (x δ : ℝ) (hδ : 0 ≤ δ)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) (hts : t ≤ s) (hsδ : (s : ℝ) + δ ≤ M.T)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s))
    (hint' : IntegrableOn (fun r : ℝ => M.f θ (r + δ) (η r.toNNReal ω) +
      M.H θ (r + δ) (Z r.toNNReal ω)) (Icc (t : ℝ) s)) :
    |(x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) -
      M.fwd θ t x η Z J s ω| ≤ 2 * ((s : ℝ) - t) * M.ρ δ ∧
    2 * ((s : ℝ) - t) * M.ρ δ ≤ 2 * M.T * M.ρ δ := by sorry
end DynPrincipalAgent.HJB
