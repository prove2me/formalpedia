-- Prove2me | Theorems.hex_98.hex_65.Thm_GlobalTheory_ThLoc_GoodTwo_norm_three_padicComplex_two
-- name    : GlobalTheory.ThLoc.GoodTwo.norm_three_padicComplex_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:08:34.971713+00:00
-- url     : https://prove2.me/theorems/98650b90-9336-505f-9d9c-05c3ac883988
-- title:
--   Good Two: norm three padic Complex two
-- statement:
--   The Good Two construction uses the norm three padic Complex two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsUnitConjugateNormTwoPowerTwoAdic.lean#L243-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsUnitConjugateNormTwoPowerTwoAdic.lean#L243-L249

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)

theorem GlobalTheory.ThLoc.GoodTwo.norm_three_padicComplex_two : ‖(3 : ℂ_[2])‖ = 1 := by sorry
