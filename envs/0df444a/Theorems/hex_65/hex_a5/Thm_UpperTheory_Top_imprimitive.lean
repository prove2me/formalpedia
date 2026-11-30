-- Prove2me | Theorems.hex_65.hex_a5.Thm_UpperTheory_Top_imprimitive
-- name    : UpperTheory.Top.imprimitive
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T14:40:36.788832+00:00
-- url     : https://prove2.me/theorems/65a516ef-6921-488f-af31-ffb130f2727f
-- title:
--   Top: imprimitive
-- statement:
--   The Top construction uses the imprimitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/Imprimitive.lean#L5-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/Imprimitive.lean#L5-L35

import Definitions.hex_1f.hex_c3.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ExplicitFormulaErrorOfHostConditions
import Definitions.hex_eb.hex_bf.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imprimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HC

theorem UpperTheory.Top.imprimitive :
    ZeroFreeAll → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
      DirichletCharacter.LFunction χ s ≠ 0 := by sorry
