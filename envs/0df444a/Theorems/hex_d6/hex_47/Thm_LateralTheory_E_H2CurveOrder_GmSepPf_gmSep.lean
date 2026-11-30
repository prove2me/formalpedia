-- Prove2me | Theorems.hex_d6.hex_47.Thm_LateralTheory_E_H2CurveOrder_GmSepPf_gmSep
-- name    : LateralTheory.E.H2CurveOrder.GmSepPf.gmSep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:07.540524+00:00
-- url     : https://prove2.me/theorems/d647ca3b-92db-50e0-97df-6a311e68a843
-- title:
--   Gm Sep Pf: gm Sep
-- statement:
--   The Gm Sep Pf construction uses the gm Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/GmSepPf.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/GmSepPf.lean#L44-L55

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.GmSepPf

theorem LateralTheory.E.H2CurveOrder.GmSepPf.gmSep : LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.GmSep := by sorry
