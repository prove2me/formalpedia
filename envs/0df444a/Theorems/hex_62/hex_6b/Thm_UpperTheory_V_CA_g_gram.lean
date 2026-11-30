-- Prove2me | Theorems.hex_62.hex_6b.Thm_UpperTheory_V_CA_g_gram
-- name    : UpperTheory.V.CA.g_gram
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:16.377086+00:00
-- url     : https://prove2.me/theorems/626b7886-44c7-5951-ab8c-aa865074dc31
-- title:
--   CA: g gram
-- statement:
--   The CA construction uses the g gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/GGram.lean#L5-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/GGram.lean#L5-L72

import Mathlib
import Definitions.hex_79.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.CA.g_gram :
    ∀ (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] (s : Set (Matrix ι ι K)),
      Submodule.span K s = ⊤ ↔ ∃ x : ι × ι → Matrix ι ι K, (∀ a, x a ∈ s) ∧
        Matrix.det (Matrix.of fun a b : ι × ι => (x a * x b).trace) ≠ 0 := by sorry
