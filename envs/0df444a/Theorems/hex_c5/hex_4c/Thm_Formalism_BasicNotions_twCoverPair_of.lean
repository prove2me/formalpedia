-- Prove2me | Theorems.hex_c5.hex_4c.Thm_Formalism_BasicNotions_twCoverPair_of
-- name    : Formalism.BasicNotions.twCoverPair_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:22.509055+00:00
-- url     : https://prove2.me/theorems/c54cc3fa-2ee3-4ef9-acbe-1bab2259b258
-- title:
--   Basic Notions: tw Cover Pair of
-- statement:
--   The Basic Notions construction uses the tw Cover Pair of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTies.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTies.lean#L34-L36

import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S
noncomputable section
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.twCoverPair_of {D : Formalism.BasicNotions.D7} (h : NTw.CoverAtSplitPlaces D.ntw) : TwCoverPair D := by sorry
