-- Prove2me | Theorems.hex_7b.hex_f4.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPf_res_comp
-- name    : LateralTheory.E.H2CurveOrder.TwLocGenPf.res_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:57:59.306146+00:00
-- url     : https://prove2.me/theorems/7bf4de10-b1fe-5515-a1d1-960e536212c1
-- title:
--   Tw Loc Gen Pf: res comp
-- statement:
--   The Tw Loc Gen Pf construction uses the res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPf.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPf.lean#L9-L11

import Definitions.hex_69.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPfSec
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.TwLocGenPf
open LateralTheory.E.H2CurveOrder.TwLocGenPfSec

theorem LateralTheory.E.H2CurveOrder.TwLocGenPf.res_comp {R : Type} [CommRing R] {F : Shv R} {W V U : Scheme.{0}} (h : W ⟶ V) (g : V ⟶ U) (y : Sec F U) :
    Sec.res (h ≫ g) y = Sec.res h (Sec.res g y) := by sorry
