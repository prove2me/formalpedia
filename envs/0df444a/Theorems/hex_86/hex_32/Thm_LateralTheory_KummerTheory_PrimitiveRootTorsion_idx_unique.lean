-- Prove2me | Theorems.hex_86.hex_32.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_idx_unique
-- name    : LateralTheory.KummerTheory.PrimitiveRootTorsion.idx_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:20.666219+00:00
-- url     : https://prove2.me/theorems/8632c5a8-e61d-579f-a592-6ab4aef7ec03
-- title:
--   Primitive Root Torsion: idx unique
-- statement:
--   The Primitive Root Torsion construction uses the idx unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L61-L65

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PrimitiveRootTorsion
variable {q : ℕ} [NeZero q] {B : Type} [CommRing B] [IsLocalRing B]

theorem LateralTheory.KummerTheory.PrimitiveRootTorsion.idx_unique (hq : IsUnit (q : B)) (ζ : Prim q B) {a b : (ZMod q)ˣ}
    (h : ζ.1 ^ (a : ZMod q).val = ζ.1 ^ (b : ZMod q).val) : a = b := by sorry
