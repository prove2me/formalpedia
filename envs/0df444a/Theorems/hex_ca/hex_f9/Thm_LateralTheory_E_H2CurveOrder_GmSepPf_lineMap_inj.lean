-- Prove2me | Theorems.hex_ca.hex_f9.Thm_LateralTheory_E_H2CurveOrder_GmSepPf_lineMap_inj
-- name    : LateralTheory.E.H2CurveOrder.GmSepPf.lineMap_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:09.132365+00:00
-- url     : https://prove2.me/theorems/caf923b6-4fc0-5e12-bdf3-79b46df9d413
-- title:
--   Gm Sep Pf: line Map inj
-- statement:
--   The Gm Sep Pf construction uses the line Map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/GmSepPf.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/GmSepPf.lean#L14-L17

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

theorem LateralTheory.E.H2CurveOrder.GmSepPf.lineMap_inj (V : Scheme.{0}) (a b : Γ(V, ⊤)) (h : lineMap V a = lineMap V b) : a = b := by sorry
