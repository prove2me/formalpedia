-- Prove2me | Theorems.hex_ca.hex_2d.Thm_GlobalTheory_VolPoly_cast_eval
-- name    : GlobalTheory.VolPoly.cast_eval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:44:53.454158+00:00
-- url     : https://prove2.me/theorems/ca2d3bde-eeaa-5c4e-9144-b52b3bfa8e90
-- title:
--   Vol Poly: cast eval
-- statement:
--   The Vol Poly construction uses the cast eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomogeneousPolynomialVolumePullbackCombina.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomogeneousPolynomialVolumePullbackCombina.lean#L21-L24

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDivStatement
import Definitions.hex_0c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsGrowthBasicPropertiesAbelianVarietyStatement
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarizedAbelianAmpleExistsPositiveVolumeStatement
import Definitions.hex_37.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousVolumeVeryAmpleProductsStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Definitions.hex_08.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousPolynomialVolumePullbackCombina
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolPoly
open Filter Topology MvPolynomial
variable {I κ : Type} [Fintype I] [Fintype κ]
omit [Fintype κ]

theorem GlobalTheory.VolPoly.cast_eval (x : κ → ℚ) (Φ : MvPolynomial κ ℚ) :
    ((eval x Φ : ℚ) : ℝ) = eval (fun k => (x k : ℝ)) (map (Rat.castHom ℝ) Φ) := by sorry
