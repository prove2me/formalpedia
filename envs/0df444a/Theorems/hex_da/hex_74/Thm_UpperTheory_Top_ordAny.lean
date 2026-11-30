-- Prove2me | Theorems.hex_da.hex_74.Thm_UpperTheory_Top_ordAny
-- name    : UpperTheory.Top.ordAny
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:17:14.623935+00:00
-- url     : https://prove2.me/theorems/da749e3e-bfc3-54fc-8227-a1fa02bbef6e
-- title:
--   Top: ord Any
-- statement:
--   The Top construction uses the ord Any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/OrdAny.lean#L86-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/OrdAny.lean#L86-L107

import Definitions.hex_1c.hex_d5.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistForm
import Definitions.hex_43.hex_e6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyLevel
import Definitions.hex_4a.hex_b4.Def_Development_AutomorphicArithmetic_CharacterBoxes_OrdAny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HC Formalism.FrobeniusOrbits UpperTheory.Top

theorem UpperTheory.Top.ordAny :
    ∀ (M : ℕ) [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M)), ∃ c e0 : ℕ, 1 ≤ c ∧ c ≤ Nat.card Ξ ∧
      ∀ e ≥ e0, (AnyGrp.frame Ξ e).ord = c * 2 ^ e := by sorry
