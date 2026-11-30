-- Prove2me | Theorems.hex_d7.hex_ab.Thm_GlobalTheory_GLm_TraceTail_val_diag1
-- name    : GlobalTheory.GLm.TraceTail.val_diag1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:48:00.777891+00:00
-- url     : https://prove2.me/theorems/d7ab28e7-2c28-5447-b2de-513cf6932dc0
-- title:
--   Trace Tail: val diag1
-- statement:
--   The Trace Tail construction uses the val diag1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L95-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L95-L110

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.TraceTail.val_diag1 {k : ℕ} (n : ℕ) (u : Gn g k) (hu : IsUniUp (u : Mt g k)) :
    ((diag1 u n : Gn g n) : Mt g n) = fun i j : Fin n =>
      if (i : ℕ) < k ∧ (j : ℕ) < k then entN (u : Mt g k) i j else (1 : Mt g n) i j := by sorry
