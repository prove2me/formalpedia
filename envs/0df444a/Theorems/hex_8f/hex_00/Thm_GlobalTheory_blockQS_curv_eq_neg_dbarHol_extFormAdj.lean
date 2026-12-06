-- Prove2me | Theorems.hex_8f.hex_00.Thm_GlobalTheory_blockQS_curv_eq_neg_dbarHol_extFormAdj
-- name    : GlobalTheory.blockQS_curv_eq_neg_dbarHol_extFormAdj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:16.180305+00:00
-- url     : https://prove2.me/theorems/8f00d68f-6a2a-5d02-822f-34ab30b921a9
-- title:
--   Global Theory: block QS curv eq neg dbar Hol ext Form Adj
-- statement:
--   The Global Theory construction uses the block QS curv eq neg dbar Hol ext Form Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureQuotientSubBlock.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureQuotientSubBlock.lean#L11-L24

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_46.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureQuotientSubBlock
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

theorem GlobalTheory.blockQS_curv_eq_neg_dbarHol_extFormAdj {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m]
    [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsHermFrame U H)
    (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U) (ξ η : V) :
    blockQS (curv H z ξ η) = -dbarHol (extFormAdj H) z ξ η := by sorry
