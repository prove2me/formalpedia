-- Prove2me | Theorems.hex_6c.hex_be.Thm_GlobalTheory_ZH_TestSpan_norm_sum_lt
-- name    : GlobalTheory.ZH.TestSpan.norm_sum_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:22:05.882049+00:00
-- url     : https://prove2.me/theorems/6cbe4bea-f368-579f-8300-32a32a190ba1
-- title:
--   Test Span: norm sum lt
-- statement:
--   The Test Span construction uses the norm sum lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L22-L25

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestSpan
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

theorem GlobalTheory.ZH.TestSpan.norm_sum_lt {I : Type} [Fintype I] (f : I → PadicAlgCl p) {ε : ℝ} (hε : 0 < ε) (h : ∀ i, ‖f i‖ < ε) :
    ‖∑ i, f i‖ < ε := by sorry
