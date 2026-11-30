-- Prove2me | Theorems.hex_69.hex_2b.Thm_O3_euclideanEstimateState_succ_cumulative
-- name    : O3.euclideanEstimateState_succ_cumulative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:27:07.171984+00:00
-- url     : https://prove2.me/theorems/692bb2d1-7fdb-4a6a-a430-ecce4b290086
-- title:
--   O3: euclidean Estimate State succ cumulative
-- statement:
--   The O3 construction uses the euclidean Estimate State succ cumulative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean#L99-L105
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean#L99-L105

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
set_option autoImplicit true
open O3

theorem O3.euclideanEstimateState_succ_cumulative {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) (k : ℕ) :
    (euclideanEstimateState P M (k + 1)).cumulativeGradient =
      (euclideanEstimateState P M k).cumulativeGradient +
        euclideanWeight (euclideanA k) •
          (euclideanEstimateObservation P M k).gradient := by sorry
