-- Prove2me | Theorems.hex_60.hex_25.Thm_GlobalTheory_exists_rat_det_ne_zero_of_symplectic
-- name    : GlobalTheory.exists_rat_det_ne_zero_of_symplectic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:07.681262+00:00
-- url     : https://prove2.me/theorems/60255ca1-5bb6-5660-a6fa-f99b21443747
-- title:
--   Global Theory: exists rat det ne zero of symplectic
-- statement:
--   The Global Theory construction uses the exists rat det ne zero of symplectic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L189-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L189-L219

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]

theorem GlobalTheory.exists_rat_det_ne_zero_of_symplectic (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hγ : γ ∈ symplecticGroup l ℝ) :
    ∃ t : ℚ, ((1 + γ) + (t : ℝ) • (J l ℝ * (1 - γ))).det ≠ 0 := by sorry
