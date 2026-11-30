-- Prove2me | Theorems.hex_a7.hex_0b.Thm_GlobalTheory_DefPt_Model_evalAt_mul
-- name    : GlobalTheory.DefPt.Model.evalAt_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:32:08.662138+00:00
-- url     : https://prove2.me/theorems/a70bd7ca-b109-5834-9aac-5166684bff65
-- title:
--   Model: eval At mul
-- statement:
--   The Model construction uses the eval At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L99-L105

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul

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

theorem GlobalTheory.DefPt.Model.evalAt_mul (la : Fin n → ℕ) {K : Type} [Field K] [CharZero K] (g y : Matrix (Fin n) (Fin n) K) (j : Idx la) :
    evalAt (g * y) (map (Int.castRingHom K) (intVec la j)) =
      ∑ i, rhoMat la g i j * evalAt y (map (Int.castRingHom K) (intVec la i)) := by sorry
