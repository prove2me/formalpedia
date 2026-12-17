-- Prove2me | Theorems.hex_a0.hex_95.Thm_PrivPrivSPA_common_value_split
-- name    : PrivPrivSPA.common_value_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:06:49.630805+00:00
-- url     : https://prove2.me/theorems/a095daaf-6610-54c1-8111-e599a898450d
-- title:
--   Every efficient split for common values
-- statement:
--   When every support profile has a common value, any revenue $0\le R\le m$, with $m$ the mean common value, is attainable under private private information. The resulting efficient equilibrium has $$\mathrm{Rev}=R,\qquad\mathrm{BS}=m-R.$$
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Theorem 5.1, pp. 23, 31–32, common-value specialization.

import Theorems.hex_e1.hex_84.Thm_PrivPrivSPA_surplus_add_revenue
import Theorems.hex_8f.hex_ad.Thm_PrivPrivSPA_posterior_price_equilibrium
import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA MeasureTheory ProbabilityTheory
variable {N : ℕ} {P : SymPrior N}

theorem PrivPrivSPA.common_value_split {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N)
    (hcommon : ∀ v ∈ P.pmf.support, ∀ i j, v i = v j)
    (R : ℝ) (hR : 0 ≤ R) (hRM : R ≤ P.welMax) :
    ∃ I : RealInfo P, I.IsPrivatePrivate ∧ I.IsBNE (truthful N P.vbar) ∧ I.IsEfficient (truthful N P.vbar) ∧
      I.revenue (truthful N P.vbar) = R ∧ I.surplus (truthful N P.vbar) = P.welMax-R := by sorry
