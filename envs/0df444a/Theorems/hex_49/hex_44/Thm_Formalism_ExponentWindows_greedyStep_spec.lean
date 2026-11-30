-- Prove2me | Theorems.hex_49.hex_44.Thm_Formalism_ExponentWindows_greedyStep_spec
-- name    : Formalism.ExponentWindows.greedyStep_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:20:51.792344+00:00
-- url     : https://prove2.me/theorems/4944fe2d-966c-4104-bd22-51e35e89e6e3
-- title:
--   Exponent Windows: greedy Step spec
-- statement:
--   The Exponent Windows construction uses the greedy Step spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L31-L61

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} {A F : ℕ → Prop}

theorem Formalism.ExponentWindows.greedyStep_spec (hFA : ∀ y, F y → A y) (hn : 0 < n) (hF0 : F 0)
    (hFper : ∀ y, F (y + n) ↔ F y)
    (hsp : ∀ y, F y → ∀ i, 1 ≤ i → i < j → ¬ F (y + i))
    (hup : ∀ x, A x → (∀ i, 1 ≤ i → i < j → ¬ F (x + i)) →
      ¬ (A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i)) →
      ∃ y, x < y ∧ y ≤ x + 3 * j + 1 ∧ F y)
    (x : ℕ) (hAx : A x) (hIx : ∀ i, 1 ≤ i → i < j → ¬ F (x + i)) :
    x + j ≤ greedyStep j A F x ∧ greedyStep j A F x ≤ x + 3 * j + 1 ∧
    A (greedyStep j A F x) ∧ (∀ i, 1 ≤ i → i < j → ¬ F (greedyStep j A F x + i)) ∧
    (∀ y, F y → x < y → greedyStep j A F x ≤ y) := by sorry
