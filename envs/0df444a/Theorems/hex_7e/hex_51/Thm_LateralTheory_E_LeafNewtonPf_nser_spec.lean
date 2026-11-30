-- Prove2me | Theorems.hex_7e.hex_51.Thm_LateralTheory_E_LeafNewtonPf_nser_spec
-- name    : LateralTheory.E.LeafNewtonPf.nser_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:44.76494+00:00
-- url     : https://prove2.me/theorems/7e512ee1-8d0a-570c-b48e-9b5da1241d46
-- title:
--   Leaf Newton Pf: nser spec
-- statement:
--   The Leaf Newton Pf construction uses the nser spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L18-L21

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_9d.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafNewtonPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open LateralTheory LateralTheory.E LateralTheory.E.LeafNewtonPf

theorem LateralTheory.E.LeafNewtonPf.nser_spec {A : Type 1} [CommRing A] (c : ℕ → A) (h0 : c 0 = 1) :
    nser c * mk c = -(X * derivative A (mk c)) := by sorry
