-- Prove2me | Theorems.hex_50.hex_1d.Thm_KStar_Choice_rootData_field
-- name    : KStar.Choice.rootData_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:16:46.671442+00:00
-- url     : https://prove2.me/theorems/501d6e7f-7c0d-5602-8c9b-d4deb72b8a4c
-- title:
--   Choice: root Data field
-- statement:
--   The Choice construction uses the root Data field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCField.lean#L112-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCField.lean#L112-L140

import Definitions.hex_df.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open KStar KStar.Choice
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}

theorem KStar.Choice.rootData_field {S L : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (hunr : ∀ l, l.Prime → l ≠ 2 → l ∉ S → l ∉ L → RamLE E l 1)
    (hL : ∀ l ∈ L, l.Prime ∧ 3 < l ∧ RamLE E l 2) :
    RootData S L (rootNu E) (rootDeg E) := by sorry
