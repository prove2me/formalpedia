-- Prove2me | Theorems.hex_c9.hex_f3.Thm_BoundedRandDistortion_theorem_5_1_repapx_ml_distortion
-- name    : BoundedRandDistortion.theorem_5_1_repapx_ml_distortion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:42.016921+00:00
-- url     : https://prove2.me/theorems/c9f321e5-3fef-512a-9ca0-1636a58d6878
-- title:
--   Theorem 5.1 — $\varepsilon^2$-RepApx Maximal Lotteries have distortion at most $3+28\varepsilon$
-- statement:
--   For every $0\le\varepsilon<1/\sqrt{10}$, in every election, every $\varepsilon^2$-RepApx Maximal Lottery has metric distortion at most $3+28\varepsilon$.
--
--   Differences from the source:
--   - reading: ε < 1/√10 → 0 ≤ ε < 1/√10; reason: a negative ε would give a bound below 3, which is not intended; ε is an approximation parameter
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Theorem 5.1, p. 23 (PDF 25)

import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Theorem 5.1 (PDF p. 25). In any election and for any `0 ≤ ε < 1/√10`, every `ε²`-RepApx
Maximal Lottery has metric distortion at most `3 + 28ε`. -/
theorem theorem_5_1_repapx_ml_distortion (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / Real.sqrt 10)
    {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] (E : Election V C) (D : C → ℝ)
    (hD : IsRepApxMaximalLottery E (ε ^ 2) D) :
    LotteryDistortionAtMost E D (3 + 28 * ε) := by sorry

end BoundedRandDistortion
