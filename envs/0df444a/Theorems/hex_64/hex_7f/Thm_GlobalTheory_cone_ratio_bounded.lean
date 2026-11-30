-- Prove2me | Theorems.hex_64.hex_7f.Thm_GlobalTheory_cone_ratio_bounded
-- name    : GlobalTheory.cone_ratio_bounded
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:44:12.656494+00:00
-- url     : https://prove2.me/theorems/647fe497-4492-4cfc-bb59-b749d1907e63
-- title:
--   Global Theory: cone ratio bounded
-- statement:
--   The Global Theory construction uses the cone ratio bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeCoordinateRatioBounded.lean#L5-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeCoordinateRatioBounded.lean#L5-L34

import Mathlib
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeCoordinateRatioBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.cone_ratio_bounded (a : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Fin a → ℝ, (∀ i, 0 < r i) →
      (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) →
      ∀ p q : Fin a, p ≤ q → r q / r p ≤ C := by sorry
