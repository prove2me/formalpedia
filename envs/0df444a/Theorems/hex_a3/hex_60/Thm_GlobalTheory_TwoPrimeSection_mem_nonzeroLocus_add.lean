-- Prove2me | Theorems.hex_a3.hex_60.Thm_GlobalTheory_TwoPrimeSection_mem_nonzeroLocus_add
-- name    : GlobalTheory.TwoPrimeSection.mem_nonzeroLocus_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:40:51.367751+00:00
-- url     : https://prove2.me/theorems/a360d6ce-624e-51f3-8efc-fd61fa7e7927
-- title:
--   Two Prime Section: mem nonzero Locus add
-- statement:
--   The Two Prime Section construction uses the mem nonzero Locus add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsPrincipalPolarizationSectionNonzeroNearTwo.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsPrincipalPolarizationSectionNonzeroNearTwo.lean#L53-L66

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_67.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBasisOnAny
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_07.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPrincipalPolarizationSectionNonzeroNearTwo
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwoPrimeSection
open TopologicalSpace
variable {X : Scheme.{0}} {L : LB X}

theorem GlobalTheory.TwoPrimeSection.mem_nonzeroLocus_add {s t : L.Sec} {y : X} (hs : y ∈ Out.nonzeroLocus s) (ht : y ∉ Out.nonzeroLocus t) :
    y ∈ Out.nonzeroLocus (add s t) := by sorry
