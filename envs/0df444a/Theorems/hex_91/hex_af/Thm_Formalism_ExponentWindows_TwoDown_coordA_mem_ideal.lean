-- Prove2me | Theorems.hex_91.hex_af.Thm_Formalism_ExponentWindows_TwoDown_coordA_mem_ideal
-- name    : Formalism.ExponentWindows.TwoDown.coordA_mem_ideal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:40:32.119127+00:00
-- url     : https://prove2.me/theorems/91af7936-f8b6-426a-bd74-53281da64718
-- title:
--   Two Down: coord A mem ideal
-- statement:
--   The Two Down construction uses the coord A mem ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L70-L73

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

theorem Formalism.ExponentWindows.TwoDown.coordA_mem_ideal (b : Module.Basis (Fin r) O (Fin r → O)) (j : Fin r)
    (J : Ideal (PowerSeries O)) (w : Fin r → PowerSeries O) (hw : ∀ i, w i ∈ J) :
    coordA b j w ∈ J := by sorry
