-- Prove2me | Theorems.hex_8e.hex_d5.Thm_LateralTheory_E_LeafTw0LocGenPfA_local_eq
-- name    : LateralTheory.E.LeafTw0LocGenPfA.local_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:37:40.770524+00:00
-- url     : https://prove2.me/theorems/8ed5dc10-a0c1-567c-aa89-d83b13be58ac
-- title:
--   Leaf Tw0 Loc Gen Pf A: local eq
-- statement:
--   The Leaf Tw0 Loc Gen Pf A construction uses the local eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PowQEqOne.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PowQEqOne.lean#L15-L32

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_b5.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_PowQEqOne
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPfA

theorem LateralTheory.E.LeafTw0LocGenPfA.local_eq {q : ℕ} [NeZero q] {B : Type} [CommRing B] [IsLocalRing B] (hq : IsUnit (q : B)) {x y : B}
    (hx : x ^ q = 1) (hy : y ^ q = 1) (hr : IsLocalRing.residue B x = IsLocalRing.residue B y) : x = y := by sorry
