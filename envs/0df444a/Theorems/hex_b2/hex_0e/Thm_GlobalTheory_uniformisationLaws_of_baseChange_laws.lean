-- Prove2me | Theorems.hex_b2.hex_0e.Thm_GlobalTheory_uniformisationLaws_of_baseChange_laws
-- name    : GlobalTheory.uniformisationLaws_of_baseChange_laws
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:17:53.148287+00:00
-- url     : https://prove2.me/theorems/b20e8a52-bc93-506f-b715-6e233fc8804d
-- title:
--   Global Theory: uniformisation Laws of base Change laws
-- statement:
--   The Global Theory construction uses the uniformisation Laws of base Change laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/UniformisationLawsOfBaseChangeLaws.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/UniformisationLawsOfBaseChangeLaws.lean#L16-L18

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_b6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationBaseChangeStatement
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniformisationLawsOfBaseChangeLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.uniformisationLaws_of_baseChange_laws :
    PolBaseChangeSt → GlobalFnsSt → SecBaseChangeSt → DVR.TwistBaseChangeStatement → Laws4 := by sorry
