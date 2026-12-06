-- Prove2me | Theorems.hex_b3.hex_a8.Thm_GlobalTheory_SubQuotChTwo_del_trace_mul
-- name    : GlobalTheory.SubQuotChTwo.del_trace_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:57:22.434964+00:00
-- url     : https://prove2.me/theorems/b3a8ed84-6fc6-578c-8a96-c27aa0b149dd
-- title:
--   Sub Quot Ch Two: del trace mul
-- statement:
--   The Sub Quot Ch Two construction uses the del trace mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L36-L49

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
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
noncomputable section
open GlobalTheory GlobalTheory.SubQuotChTwo
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
variable {m n : Type} [Fintype m] [Fintype n]
variable [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.SubQuotChTwo.del_trace_mul {A : V → Matrix m m ℂ} {B : V → Matrix n n ℂ} {X : V → Matrix n m ℂ}
    {Y : V → Matrix m n ℂ} {z : V} (hX : MContDiffAt 1 X z) (hY : MContDiffAt 1 Y z) (ξ : V) :
    del (fun x => (X x * Y x).trace) z ξ =
      (homDel A B X z ξ * Y z).trace + (X z * homDel B A Y z ξ).trace := by sorry
