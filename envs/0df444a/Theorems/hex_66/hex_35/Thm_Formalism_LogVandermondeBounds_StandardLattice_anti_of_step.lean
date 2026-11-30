-- Prove2me | Theorems.hex_66.hex_35.Thm_Formalism_LogVandermondeBounds_StandardLattice_anti_of_step
-- name    : Formalism.LogVandermondeBounds.StandardLattice.anti_of_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T09:52:25.119992+00:00
-- url     : https://prove2.me/theorems/66359148-0c09-4aba-9843-f813a764705d
-- title:
--   Standard Lattice: anti of step
-- statement:
--   The Standard Lattice construction uses the anti of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogVandermondeBounds/LogVandermondeProofs/VandNSuccRight.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogVandermondeBounds/LogVandermondeProofs/VandNSuccRight.lean#L7-L15

import Definitions.hex_dd.hex_0f.Def_Formalism_LogVandermondeBounds_VandPlace
import Definitions.hex_6e.hex_c2.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_VandNSuccRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LogVandermondeBounds Formalism.LogVandermondeBounds.StandardLattice
open Finset

theorem Formalism.LogVandermondeBounds.StandardLattice.anti_of_step (f : ℕ → ℝ) (N : ℕ) (h : ∀ i, i + 1 < N → f (i + 1) < f i) :
    ∀ i j, i < j → j < N → f j < f i := by sorry
