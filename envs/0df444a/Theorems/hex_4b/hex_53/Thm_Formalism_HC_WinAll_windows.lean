-- Prove2me | Theorems.hex_4b.hex_53.Thm_Formalism_HC_WinAll_windows
-- name    : Formalism.HC.WinAll.windows
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:30:17.752808+00:00
-- url     : https://prove2.me/theorems/4b53a7c6-9a7a-5576-9a24-865d2575f9a0
-- title:
--   Win All: windows
-- statement:
--   The Win All construction uses the windows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopWin.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopWin.lean#L14-L16

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.HC

theorem Formalism.HC.WinAll.windows {eps : ℝ} {Fm : FamCore eps} (h : WinAll Fm) (la : ℝ) : Fm.Windows la := by sorry
