-- Prove2me | Theorems.hex_70.hex_a3.Thm_GlobalTheory_HTBetti_realPointsToUnitaryGroup_val
-- name    : GlobalTheory.HTBetti.realPointsToUnitaryGroup_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:54:06.503855+00:00
-- url     : https://prove2.me/theorems/70a3ead7-9dff-5a1f-bd4f-bd362e77d17d
-- title:
--   HTBetti: real Points To Unitary Group val
-- statement:
--   The HTBetti construction uses the real Points To Unitary Group val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/RealPointsToUnitaryGroupVal.lean#L300-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/RealPointsToUnitaryGroupVal.lean#L300-L302

import Mathlib
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
import Definitions.hex_d5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankGroupCohomologyFunRep
import Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEq
import Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JmMulJm
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.LKTrip GlobalTheory.Mt.Adelic ReciprocityTheory.ChartRestriction.DS GlobalTheory.Kg
open scoped TensorProduct Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.HTBetti
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.HTBetti.realPointsToUnitaryGroup_val (g : G.GR) (v : InfinitePlace G.F) :
    ((realPointsToUnitaryGroup G g : (MatT (InfinitePlace G.F) G.n)ˣ) : MatT (InfinitePlace G.F) G.n) v =
      mat G (normR G g : ℝ ⊗[ℚ] G.C) v := by sorry
