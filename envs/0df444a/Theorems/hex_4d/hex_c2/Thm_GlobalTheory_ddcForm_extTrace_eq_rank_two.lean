-- Prove2me | Theorems.hex_4d.hex_c2.Thm_GlobalTheory_ddcForm_extTrace_eq_rank_two
-- name    : GlobalTheory.ddcForm_extTrace_eq_rank_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:17.28731+00:00
-- url     : https://prove2.me/theorems/4dc2b232-a176-5267-a785-7dd1309fbde9
-- title:
--   Global Theory: ddc Form ext Trace eq rank two
-- statement:
--   The Global Theory construction uses the ddc Form ext Trace eq rank two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTwoDdcExtTrace.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTwoDdcExtTrace.lean#L11-L30

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_d0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTrace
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
open GlobalTheory

theorem GlobalTheory.ddcForm_extTrace_eq_rank_two
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (hm : Fintype.card m = 1) (hl : Fintype.card l = 1)
    (hc : ∀ ξ η, chernOne H z ξ η = chernOne (gramS H) z ξ η + chernOne (gramQ H) z ξ η)
    (hd : ∀ ξ₁ η₁ ξ₂ η₂, ddcForm (extTrace H) z ξ₁ η₁ ξ₂ η₂ =
      chTwo (gramS H) z ξ₁ η₁ ξ₂ η₂ + chTwo (gramQ H) z ξ₁ η₁ ξ₂ η₂ - chTwo H z ξ₁ η₁ ξ₂ η₂)
    (ξ₁ η₁ ξ₂ η₂ : V) :
    ddcForm (extTrace H) z ξ₁ η₁ ξ₂ η₂ =
      chernTwo H z ξ₁ η₁ ξ₂ η₂ - wedge (chernOne (gramS H) z) (chernOne (gramQ H) z) ξ₁ η₁ ξ₂ η₂ := by sorry
