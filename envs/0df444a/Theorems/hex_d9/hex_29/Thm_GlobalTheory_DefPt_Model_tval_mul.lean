-- Prove2me | Theorems.hex_d9.hex_29.Thm_GlobalTheory_DefPt_Model_tval_mul
-- name    : GlobalTheory.DefPt.Model.tval_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:27:29.622185+00:00
-- url     : https://prove2.me/theorems/d929e009-e7c8-5c11-b2ef-3f93ef66b292
-- title:
--   Model: tval mul
-- statement:
--   The Model construction uses the tval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L107-L115

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} {n : ℕ}

theorem GlobalTheory.DefPt.Model.tval_mul (la : ∀ t, Fin (N t) → ℕ) {K : Type} [Field K] [CharZero K] (x : TIdx la → K)
    (g y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) K) :
    tval la x (fun t => g t * y t) = tval la (fibA la 1 g *ᵥ x) y := by sorry
