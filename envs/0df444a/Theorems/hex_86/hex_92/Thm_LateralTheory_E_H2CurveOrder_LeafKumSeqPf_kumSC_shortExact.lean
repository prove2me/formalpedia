-- Prove2me | Theorems.hex_86.hex_92.Thm_LateralTheory_E_H2CurveOrder_LeafKumSeqPf_kumSC_shortExact
-- name    : LateralTheory.E.H2CurveOrder.LeafKumSeqPf.kumSC_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:30:47.375043+00:00
-- url     : https://prove2.me/theorems/86923376-f300-5d17-b1a0-52ae2f3de1d4
-- title:
--   Leaf Kum Seq Pf: kum SC short Exact
-- statement:
--   The Leaf Kum Seq Pf construction uses the kum SC short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSeqPf.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSeqPf.lean#L22-L25

import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSeqPf

theorem LateralTheory.E.H2CurveOrder.LeafKumSeqPf.kumSC_shortExact (q : ℕ) : (kumSC q).ShortExact := by sorry
