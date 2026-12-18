-- Prove2me | Theorems.hex_8b.hex_49.Thm_BoundedRandDistortion_theorem_4_1_support_ml_distortion
-- name    : BoundedRandDistortion.theorem_4_1_support_ml_distortion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:54.287788+00:00
-- url     : https://prove2.me/theorems/8b49faa9-11ef-5918-9bcc-99e8d55652f2
-- title:
--   Theorem 4.1 — every candidate in the support of a Maximal Lottery has distortion at most $4+\sqrt{17}<8.124$
-- statement:
--   In any election, for every Maximal Lottery $D_{ML}$ and every $j^*\in\mathrm{Supp}(D_{ML})$: $\mathrm{SC}(j^*)\le(4+\sqrt{17})\,\mathrm{SC}(i)$ for every pseudometric consistent with the profile and every candidate $i$; moreover $4+\sqrt{17}<8.124$.
--
--   Differences from the source:
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Theorem 4.1, p. 19 (PDF 21)

import Definitions.hex_c5.hex_62.Def_BoundedRandDistortion_IsMaximalLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Theorem 4.1 (PDF p. 21). In any election, every candidate `j*` in the support of a Maximal
Lottery has distortion at most `4 + √17`: `SC(j*) ≤ (4 + √17) SC(i)` for every pseudometric
consistent with the profile and every candidate `i`; and `4 + √17 < 8.124`. -/
theorem theorem_4_1_support_ml_distortion :
    4 + Real.sqrt 17 < 8.124 ∧
      ∀ {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] (E : Election V C) (D : C → ℝ),
        IsMaximalLottery E D → ∀ jstar : C, 0 < D jstar →
          ∀ d : V ⊕ C → V ⊕ C → ℝ, IsPseudometric d → IsConsistent E d →
            ∀ i : C, socialCost d jstar ≤ (4 + Real.sqrt 17) * socialCost d i := by sorry

end BoundedRandDistortion
