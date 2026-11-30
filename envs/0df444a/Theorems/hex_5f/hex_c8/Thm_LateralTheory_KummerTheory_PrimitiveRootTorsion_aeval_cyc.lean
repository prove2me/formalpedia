-- Prove2me | Theorems.hex_5f.hex_c8.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_aeval_cyc
-- name    : LateralTheory.KummerTheory.PrimitiveRootTorsion.aeval_cyc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:56.168349+00:00
-- url     : https://prove2.me/theorems/5fc8942e-f094-5790-bb7f-5f1407442b38
-- title:
--   Primitive Root Torsion: aeval cyc
-- statement:
--   The Primitive Root Torsion construction uses the aeval cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L8-L10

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

theorem LateralTheory.KummerTheory.PrimitiveRootTorsion.aeval_cyc {S : Type} [CommRing S] (q : ℕ) (x : S) :
    aeval x (cyclotomic q ℤ) = eval x (cyclotomic q S) := by sorry
