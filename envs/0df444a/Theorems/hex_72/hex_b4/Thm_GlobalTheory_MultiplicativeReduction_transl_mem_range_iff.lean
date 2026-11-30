-- Prove2me | Theorems.hex_72.hex_b4.Thm_GlobalTheory_MultiplicativeReduction_transl_mem_range_iff
-- name    : GlobalTheory.MultiplicativeReduction.transl_mem_range_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:58:09.113439+00:00
-- url     : https://prove2.me/theorems/72b4b57b-9089-5bd5-a118-6786c517ae0c
-- title:
--   Multiplicative Reduction: transl mem range iff
-- statement:
--   The Multiplicative Reduction construction uses the transl mem range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsSemiAbelianPolarised.lean#L163-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsSemiAbelianPolarised.lean#L163-L176

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_89.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TopLePtHomPreimageSmoothOpenIff
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointEquivSmoothLocus
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftMulHomPullbackFst
import Definitions.hex_67.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyTorusExtensionSplitTorus
import Definitions.hex_01.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MemCoordOpenTwoIffNotMemRangeZero
import Definitions.hex_85.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullbackSectionNonzeroLocus
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecGeneratesSpecialFibre
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCubicalSymmetricExtension
import Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSemiAbelianPolarised
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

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
open GlobalTheory GlobalTheory.MultiplicativeReduction
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.WeierstrassCurve
open GlobalTheory.PolTranslate

theorem GlobalTheory.MultiplicativeReduction.transl_mem_range_iff {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : 𝟙_ (Over S) ⟶ G} (hx : x * x = 1)
    (z : G.left) : (transl x).left z ∈ Set.range (η[G]).left ↔ z ∈ Set.range x.left := by sorry
