-- Prove2me | Theorems.hex_6d.hex_9d.Thm_Formalism_MainNotions_Inhab_wj_core
-- name    : Formalism.MainNotions.Inhab.wj_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:23:31.357616+00:00
-- url     : https://prove2.me/theorems/6d9da798-7683-508e-838a-f91c686e05e5
-- title:
--   Inhab: wj core
-- statement:
--   The Inhab construction uses the wj core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmRec.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmRec.lean#L28-L33

import Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField

theorem Formalism.MainNotions.Inhab.wj_core (D : D7) (j : ℕ) (c : Bool) (t : G.HH D) : wj D j (tauOf D (c, t)) = (coreOf D).wjv j c t.val := by sorry
