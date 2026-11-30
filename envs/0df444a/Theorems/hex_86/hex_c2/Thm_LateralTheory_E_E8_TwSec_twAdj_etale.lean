-- Prove2me | Theorems.hex_86.hex_c2.Thm_LateralTheory_E_E8_TwSec_twAdj_etale
-- name    : LateralTheory.E.E8.TwSec.twAdj_etale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:03.75657+00:00
-- url     : https://prove2.me/theorems/86c2e7d5-8a14-567e-9570-30802374e351
-- title:
--   Tw Sec: tw Adj etale
-- statement:
--   The Tw Sec construction uses the tw Adj etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwAdjPf.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwAdjPf.lean#L26-L38

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_2d.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwAdjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec

theorem LateralTheory.E.E8.TwSec.twAdj_etale (A : Type) [CommRing A] (q : ℕ) (hq : IsUnit (q : A)) :
    Algebra.Etale A (AdjoinRoot (cyclotomic q A)) := by sorry
