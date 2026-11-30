-- Prove2me | Theorems.hex_c5.hex_62.Thm_LateralTheory_E_LeafNewtonPf_map_deriv
-- name    : LateralTheory.E.LeafNewtonPf.map_deriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:45.651548+00:00
-- url     : https://prove2.me/theorems/c5624dc6-96c8-53c2-8741-8dba6211f1e5
-- title:
--   Leaf Newton Pf: map deriv
-- statement:
--   The Leaf Newton Pf construction uses the map deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L23-L26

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

theorem LateralTheory.E.LeafNewtonPf.map_deriv {A B : Type 1} [CommRing A] [CommRing B] (φ : A →+* B) (f : PowerSeries A) :
    map φ (derivative A f) = derivative B (map φ f) := by sorry
