-- Prove2me | Theorems.hex_80.hex_1c.Thm_GlobalTheory_LN_fourth_clause_holds
-- name    : GlobalTheory.LN.fourth_clause_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:01:54.400979+00:00
-- url     : https://prove2.me/theorems/801c0075-fb31-5c83-b68f-0779efbd9f23
-- title:
--   LN: fourth clause holds
-- statement:
--   The LN construction uses the fourth clause holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FourthClauseHolds.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FourthClauseHolds.lean#L22-L24

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsArcFamilyPointWithFramesProofStatement
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTriplesTorsionStatement
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationCompleteDVRStatement
import Definitions.hex_64.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtensionSemiAbelianDiscreteValuationRingStatement
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcFamilyFourthConditionInvertiblePushforwardStatement
import Definitions.hex_e2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHoldStatement
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChangeStatement
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FourthClauseHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LN

theorem GlobalTheory.LN.fourth_clause_holds : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (p : ℕ), Y.LevelStructureConditions p → GlobalTheory.LN.Amp Y → Y.N4 := by sorry
