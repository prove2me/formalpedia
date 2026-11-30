-- Prove2me | Theorems.hex_88.hex_67.Thm_Formalism_MainNotions_GlobalTheoryTheory_jntF_lt
-- name    : Formalism.MainNotions.GlobalTheoryTheory.jntF_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:44:46.074536+00:00
-- url     : https://prove2.me/theorems/88672ee8-1c79-50b9-90a1-4f0e5aebeee2
-- title:
--   Global Theory Theory: jnt F lt
-- statement:
--   The Global Theory Theory construction uses the jnt F lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L12-L14

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.jntF_lt {a x : ℝ} (h : max 2 (a + 1) ≤ x) : a < x := by sorry
