-- Prove2me | Theorems.hex_5f.hex_3a.Thm_UpperTheory_V_AlgebraTools_exists_diag
-- name    : UpperTheory.V.AlgebraTools.exists_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:04.289737+00:00
-- url     : https://prove2.me/theorems/5f3af5c2-eb94-5d0a-9395-dfe12092d306
-- title:
--   Algebra Tools: exists diag
-- statement:
--   The Algebra Tools construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/Imports.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/Imports.lean#L7-L20

import Mathlib
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_41.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.exists_diag :
    ∀ (F : Filter ℕ), F ≤ atTop → ∀ P : ℕ → ℕ → Prop, (∀ j, ∀ᶠ N in F, P j N) →
      ∃ ν : ℕ → ℕ, Tendsto ν F atTop ∧ ∀ᶠ N in F, ∀ j ≤ ν N, P j N := by sorry
