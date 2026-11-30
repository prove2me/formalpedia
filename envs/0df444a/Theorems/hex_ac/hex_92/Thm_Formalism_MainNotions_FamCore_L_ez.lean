-- Prove2me | Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez
-- name    : Formalism.MainNotions.FamCore.L_ez
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:26:55.509321+00:00
-- url     : https://prove2.me/theorems/ac9246c4-4ee7-511c-8482-081bd189f932
-- title:
--   Fam Core: L ez
-- statement:
--   The Fam Core construction uses the L ez property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L151-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L151-L153

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.FamCore.L_ez {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (i : Fm.Ix x) : (Fm.L x i).sc.ez = Fm.ez := by sorry
