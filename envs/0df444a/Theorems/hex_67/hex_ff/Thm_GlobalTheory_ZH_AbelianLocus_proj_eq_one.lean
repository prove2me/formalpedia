-- Prove2me | Theorems.hex_67.hex_ff.Thm_GlobalTheory_ZH_AbelianLocus_proj_eq_one
-- name    : GlobalTheory.ZH.AbelianLocus.proj_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:22:18.15586+00:00
-- url     : https://prove2.me/theorems/67ffddd2-fdfc-5f88-8902-c7e424f8541f
-- title:
--   Abelian Locus: proj eq one
-- statement:
--   The Abelian Locus construction uses the proj eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/CharEqZeroOfIsProper.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/CharEqZeroOfIsProper.lean#L45-L49

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_9c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTestOfGeometricTestStatement
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_d0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CharEqZeroOfIsProper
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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.AbelianLocus
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}

theorem GlobalTheory.ZH.AbelianLocus.proj_eq_one {T : AddSubgroup S.Gam} (h : T = ⊥) : S.proj T 0 = 1 := by sorry
