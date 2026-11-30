-- Prove2me | Theorems.hex_86.hex_ee.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_uniq
-- name    : LateralTheory.KummerTheory.PrimitiveRootTorsion.uniq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:20.600283+00:00
-- url     : https://prove2.me/theorems/86eed44c-c327-51b8-a110-18be272daeb4
-- title:
--   Primitive Root Torsion: uniq
-- statement:
--   The Primitive Root Torsion construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L26-L39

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

theorem LateralTheory.KummerTheory.PrimitiveRootTorsion.uniq (hq : IsUnit (q : B)) {u v : B} (hu : u ^ q = 1) (hv : v ^ q = 1)
    (h : residue B u = residue B v) : u = v := by sorry
