-- Prove2me | Theorems.hex_bd.hex_69.Thm_GlobalTheory_HoweR_TensSup_tensAll_sup_le
-- name    : GlobalTheory.HoweR.TensSup.tensAll_sup_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:57:42.92566+00:00
-- url     : https://prove2.me/theorems/bd690fe3-08f5-5f75-b840-e9ead55e8f53
-- title:
--   Tens Sup: tens All sup le
-- statement:
--   The Tens Sup construction uses the tens All sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiTensorSpanAllFactorsSupFiniteSingleton.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiTensorSpanAllFactorsSupFiniteSingleton.lean#L11-L32

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_3d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorSpanAllFactorsSupFiniteSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.TensSup

theorem GlobalTheory.HoweR.TensSup.tensAll_sup_le {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)]
    [∀ w, Module ℂ (V w)] (U C : ∀ w, Submodule ℂ (V w)) :
    tensAll (fun w => U w ⊔ C w) ≤ tensAll U ⊔ tensAny C := by sorry
