-- Prove2me | Theorems.hex_92.hex_1f.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_ulift_smul_eq_nsmul
-- name    : LateralTheory.E.H2CurveOrder.TwLocGenPfSec.ulift_smul_eq_nsmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:56:14.173496+00:00
-- url     : https://prove2.me/theorems/921f157c-c473-56f0-8fb7-1d0fa223a20d
-- title:
--   Tw Loc Gen Pf Sec: ulift smul eq nsmul
-- statement:
--   The Tw Loc Gen Pf Sec construction uses the ulift smul eq nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean#L56-L64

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
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.TwLocGenPfSec

theorem LateralTheory.E.H2CurveOrder.TwLocGenPfSec.ulift_smul_eq_nsmul {q : ℕ} [NeZero q] {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M]
    (r : ULift.{1} (ZMod q)) (m : M) : r • m = r.down.val • m := by sorry
