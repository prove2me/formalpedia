-- Prove2me | Theorems.hex_a9.hex_17.Thm_Formalism_ExponentWindows_TwoDown_coordA_add
-- name    : Formalism.ExponentWindows.TwoDown.coordA_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:34:39.320735+00:00
-- url     : https://prove2.me/theorems/a917375b-85db-479a-b117-9c33baee70c6
-- title:
--   Two Down: coord A add
-- statement:
--   The Two Down construction uses the coord A add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L21-L23

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] {r : ℕ}

theorem Formalism.ExponentWindows.TwoDown.coordA_add (b : Module.Basis (Fin r) O (Fin r → O)) (j : Fin r)
    (w w' : Fin r → PowerSeries O) : coordA b j (w + w') = coordA b j w + coordA b j w' := by sorry
