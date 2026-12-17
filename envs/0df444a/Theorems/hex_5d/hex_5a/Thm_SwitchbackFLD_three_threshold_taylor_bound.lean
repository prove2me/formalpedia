-- Prove2me | Theorems.hex_5d.hex_5a.Thm_SwitchbackFLD_three_threshold_taylor_bound
-- name    : SwitchbackFLD.three_threshold_taylor_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:32:59.391165+00:00
-- url     : https://prove2.me/theorems/5d5afdbc-a11b-5563-b3c8-6d24d4c70b64
-- title:
--   First-order cancellation at the three purchase thresholds
-- statement:
--   Let $f$ have second derivative bounded in absolute value by $\rho$ on the radius-$r$ interval about $p$. For a nonnegative gap $e>0$ and patience multiplier $a$, set $z_0=a(q_1+2q_2)$, $z_1=aq_2-1$, and $z_2=-2$. Suppose $|z_i|\le B$ and $Be<r$. With positive weights and the three-price combination $C_e$ from (19),
--   $$
--   |C_e(f(p+ez_0),f(p+ez_1),f(p+ez_2))-f'(p)|\le(2+4q_2/q_1)\rho B^2e.
--   $$
--
--   The bound applies to a single conditional demand curve and is uniform over admissible patience multipliers once a common displacement bound is chosen.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix D.1, Lemma 3, pp. 38–40, expansion of the three same-day cutoffs in the proof of (19).

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD Set

theorem SwitchbackFLD.three_threshold_taylor_bound (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (p e a B r ρ : ℝ)
    (he : 0 < e) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hr : B*e < r)
    (f : ℝ → ℝ) (hf : DifferentiableOn ℝ f (Ioo (p-r) (p+r)))
    (hf' : DifferentiableOn ℝ (deriv f) (Ioo (p-r) (p+r)))
    (hb : ∀ x ∈ Ioo (p-r) (p+r), |deriv (deriv f) x| ≤ ρ)
    (hz : |a*(q 1+2*q 2)| ≤ B ∧ |a*q 2-1| ≤ B ∧ 2 ≤ B) :
    |threeCombo q e (f (p+(a*(q 1+2*q 2))*e)) (f (p+(a*q 2-1)*e)) (f (p-2*e))
      - deriv f p| ≤ (2+4*(q 2/q 1))*ρ*B^2*e := by sorry
