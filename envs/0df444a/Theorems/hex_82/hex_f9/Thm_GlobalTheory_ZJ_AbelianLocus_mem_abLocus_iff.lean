-- Prove2me | Theorems.hex_82.hex_f9.Thm_GlobalTheory_ZJ_AbelianLocus_mem_abLocus_iff
-- name    : GlobalTheory.ZJ.AbelianLocus.mem_abLocus_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:59:44.787576+00:00
-- url     : https://prove2.me/theorems/82f93054-bfbf-5b12-9f3c-8a0af9360a66
-- title:
--   Abelian Locus: mem ab Locus iff
-- statement:
--   The Abelian Locus construction uses the mem ab Locus iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsProperIffOfSplit.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsProperIffOfSplit.lean#L43-L56

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_5b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitChartsTorusExtensionOverFieldStatement
import Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightedProjectiveChartsSplitGenericPointStatement
import Definitions.hex_b7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDenseClosedPointsChartSplittingStatement
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitMemRangeJKOfMemRangeJ
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_1e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperIffOfSplit
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.AbelianLocus

theorem GlobalTheory.ZJ.AbelianLocus.mem_abLocus_iff {S G₁ : Scheme.{0}} (G : Over S) [IsSeparated G.hom] [LocallyOfFiniteType G.hom]
    {K : Type} [Field K] {t : Sp K ⟶ S} {φ : G₁ ⟶ G.left} {f : G₁ ⟶ Sp K} (h : IsPullback φ f G.hom t)
    (p : Sp K) : t p ∈ abLocus G ↔ IsProper f := by sorry
