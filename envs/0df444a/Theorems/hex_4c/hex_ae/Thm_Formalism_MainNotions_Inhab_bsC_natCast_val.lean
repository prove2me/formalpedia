-- Prove2me | Theorems.hex_4c.hex_ae.Thm_Formalism_MainNotions_Inhab_bsC_natCast_val
-- name    : Formalism.MainNotions.Inhab.bsC_natCast_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:09.428145+00:00
-- url     : https://prove2.me/theorems/4cae0ca7-df59-50c4-bbae-da214c4602f9
-- title:
--   Inhab: bs C nat Cast val
-- statement:
--   The Inhab construction uses the bs C nat Cast val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L113-L115

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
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
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.bsC_natCast_val (N : ℕ) [NeZero N] (h t : ℕ) :
    (bsC (h : ZMod N) (t : ZMod N)).val = bsVal N (h % N) (t % N) := by sorry
