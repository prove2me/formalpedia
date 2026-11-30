-- Prove2me | Theorems.hex_b0.hex_1e.Thm_GlobalTheory_trace_actH_eq_trace_actT
-- name    : GlobalTheory.trace_actH_eq_trace_actT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:48:51.760954+00:00
-- url     : https://prove2.me/theorems/b01ec182-1640-4bb8-897b-2eb55552cf0f
-- title:
--   Global Theory: trace act H eq trace act T
-- statement:
--   The Global Theory construction uses the trace act H eq trace act T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SandwichDatumTraceEq.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SandwichDatumTraceEq.lean#L12-L25

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_90.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfIsDomainMuNeZeroStatement
import Definitions.hex_ea.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSandwichTraceEqStatement
import Definitions.hex_ad.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.trace_actH_eq_trace_actT : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ) (a : Λ), (actH D a).trace = (actT D a).trace ∧ (actT D a).trace = padicToO p O (D.ρT a).trace := by sorry
