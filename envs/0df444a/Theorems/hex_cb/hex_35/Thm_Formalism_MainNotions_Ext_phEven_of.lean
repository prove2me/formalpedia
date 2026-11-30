-- Prove2me | Theorems.hex_cb.hex_35.Thm_Formalism_MainNotions_Ext_phEven_of
-- name    : Formalism.MainNotions.Ext.phEven_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:15:01.679957+00:00
-- url     : https://prove2.me/theorems/cb35bb8d-4a80-5b6d-bf04-a513486199a8
-- title:
--   Ext: ph Even of
-- statement:
--   The Ext construction uses the ph Even of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/PhEvenOf.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/PhEvenOf.lean#L16-L26

import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
import Definitions.hex_cc.hex_57.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TransInvOf
import Definitions.hex_b7.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetLat
import Definitions.hex_1e.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhEvenOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric

theorem Formalism.MainNotions.Ext.phEven_of (HI : IdealLattice) (HP : PhEvenG) (D : D7) : GL3Theta.phEven D := by sorry
