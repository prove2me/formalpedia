-- Prove2me | Theorems.hex_50.hex_e8.Thm_Formalism_HC_ModData_iso_generator
-- name    : Formalism.HC.ModData.iso_generator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:32:50.874468+00:00
-- url     : https://prove2.me/theorems/50e88ca8-414b-5630-9db2-f0094d7b17ef
-- title:
--   Mod Data: iso generator
-- statement:
--   The Mod Data construction uses the iso generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyFrame.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyFrame.lean#L110-L113

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_3d.hex_1e.Thm_Formalism_HC_EvenData_iso_generator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)

theorem Formalism.HC.ModData.iso_generator : D.iso (D.frame.iota D.frame.a0) = D.gen := by sorry
