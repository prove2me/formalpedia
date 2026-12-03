-- Prove2me | Theorems.hex_65.hex_c8.Thm_GlobalTheory_UU_Eqv_pull_val
-- name    : GlobalTheory.UU.Eqv.pull_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:24:16.929123+00:00
-- url     : https://prove2.me/theorems/65c88e61-c587-5894-80eb-adca467864bd
-- title:
--   Eqv: pull val
-- statement:
--   The Eqv construction uses the pull val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorusTorsionToAbelianTorsionThetaAction.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorusTorsionToAbelianTorsionThetaAction.lean#L51-L53

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionOverZero
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RedIffReduction
import Definitions.hex_58.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsZeroOfRed
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansionsStatement
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusTorsionToAbelianTorsionThetaAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Eqv
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {T : Over (Spec (CommRingCat.of R))} {φ : TF (R := R) F ⟶ T}

theorem GlobalTheory.UU.Eqv.pull_val {g : GtPt D T} {g' : GtPtF D F} (h : GtPt.IsPullF F φ.left g g') (χ : D.X) {y J}
    (hJ : Good D.P.L y J) : val (g'.s χ) (𝟙 _) y J = val (g.s χ) φ.left y J := by sorry
