-- Prove2me | Theorems.hex_c8.hex_53.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_eq_pow_dom
-- name    : LateralTheory.E.H2CurveOrder.TwLocGenPfSec.eq_pow_dom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:56:15.372495+00:00
-- url     : https://prove2.me/theorems/c853b70d-7a9e-57aa-a3d7-d353e4bb9d42
-- title:
--   Tw Loc Gen Pf Sec: eq pow dom
-- statement:
--   The Tw Loc Gen Pf Sec construction uses the eq pow dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean#L181-L186

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_69.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPfSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.TwLocGenPfSec

theorem LateralTheory.E.H2CurveOrder.TwLocGenPfSec.eq_pow_dom {K : Type} [CommRing K] [IsDomain K] (q : ℕ) [NeZero q] (z x : K)
    (hz : IsPrimitiveRoot z q) (hx : IsPrimitiveRoot x q) : ∃ b : (ZMod q)ˣ, x = z ^ (b : ZMod q).val := by sorry
