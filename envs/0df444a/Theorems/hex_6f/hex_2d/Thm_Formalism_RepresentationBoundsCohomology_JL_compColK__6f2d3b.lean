-- Prove2me | Theorems.hex_6f.hex_2d.Thm_Formalism_RepresentationBoundsCohomology_JL_compColK__6f2d3b
-- name    : Formalism.RepresentationBoundsCohomology.JL.compColK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:49:43.449171+00:00
-- url     : https://prove2.me/theorems/6f2d3ba9-27ba-50d4-b901-547e1e52f284
-- title:
--   JL: comp Col K
-- statement:
--   The JL construction uses the comp Col K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/CompColk.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/CompColk.lean#L14-L19

import Definitions.hex_72.hex_f7.Def_Formalism_WachLatticeTwists_SplitLocalLifts_StatCompColk
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
import Definitions.hex_3d.hex_86.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_LocLift
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_65.hex_85.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_CompColk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR

theorem Formalism.RepresentationBoundsCohomology.JL.compColK : StatCompColK := by sorry
