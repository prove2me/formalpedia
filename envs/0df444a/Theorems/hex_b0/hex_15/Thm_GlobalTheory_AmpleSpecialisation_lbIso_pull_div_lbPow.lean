-- Prove2me | Theorems.hex_b0.hex_15.Thm_GlobalTheory_AmpleSpecialisation_lbIso_pull_div_lbPow
-- name    : GlobalTheory.AmpleSpecialisation.lbIso_pull_div_lbPow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:59:31.348827+00:00
-- url     : https://prove2.me/theorems/b0157d37-ab9d-567d-9712-d65797d47bd7
-- title:
--   Ample Specialisation: lb Iso pull div lb Pow
-- statement:
--   The Ample Specialisation construction uses the lb Iso pull div lb Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSecNeZeroOfLbIso.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSecNeZeroOfLbIso.lean#L42-L49

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_cd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVarietyStatement
import Definitions.hex_3f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionsCoverCubeEffectiveAbelianVarietyStatement
import Definitions.hex_45.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfCubeDivGeneratedFieldStatement
import Definitions.hex_7e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecRelAmplePowDivNeZeroStatement
import Definitions.hex_80.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionNeZeroFibreOfGenericSectionStatement
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianSchemeStatement
import Definitions.hex_55.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecNeZeroOfLbIso
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.AmpleSpecialisation

theorem GlobalTheory.AmpleSpecialisation.lbIso_pull_div_lbPow {X Y : Scheme.{0}} {L M : LB X} (hL : L.IsLB) (hM : M.IsLB) (f : Y ⟶ X) (a : ℕ) :
    LBIso ((LB.div (lbPow M a) L).pull f) (LB.div (lbPow (M.pull f) a) (L.pull f)) := by sorry
