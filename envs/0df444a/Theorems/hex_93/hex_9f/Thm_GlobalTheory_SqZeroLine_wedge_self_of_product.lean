-- Prove2me | Theorems.hex_93.hex_9f.Thm_GlobalTheory_SqZeroLine_wedge_self_of_product
-- name    : GlobalTheory.SqZeroLine.wedge_self_of_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:57:06.19809+00:00
-- url     : https://prove2.me/theorems/939fdbf9-c89a-5a09-b3d3-ce86d004734a
-- title:
--   Sq Zero Line: wedge self of product
-- statement:
--   The Sq Zero Line construction uses the wedge self of product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceWedgeSelfEqZero.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceWedgeSelfEqZero.lean#L21-L24

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_a4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceWedgeSelfEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
open GlobalTheory GlobalTheory.SqZeroLine

theorem GlobalTheory.SqZeroLine.wedge_self_of_product {V : Type} (α : V → V → ℂ) (g f : V → ℂ) (c : ℂ)
    (hα : ∀ ξ η, α ξ η = c * g ξ * f η) (ξ₁ η₁ ξ₂ η₂ : V) :
    wedge α α ξ₁ η₁ ξ₂ η₂ = 0 := by sorry
