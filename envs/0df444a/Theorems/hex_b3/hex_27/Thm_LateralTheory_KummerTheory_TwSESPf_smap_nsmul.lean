-- Prove2me | Theorems.hex_b3.hex_27.Thm_LateralTheory_KummerTheory_TwSESPf_smap_nsmul
-- name    : LateralTheory.KummerTheory.TwSESPf.smap_nsmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:28.860903+00:00
-- url     : https://prove2.me/theorems/b327e781-4546-442b-881d-89122006ceaf
-- title:
--   Tw SESPf: smap nsmul
-- statement:
--   The Tw SESPf construction uses the smap nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSESPf.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSESPf.lean#L18-L22

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_7c.hex_6f.Def_Development_EtaleCohomology_KummerTheory_TwSESPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSESPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.TwSESPf.smap_nsmul {R : Type} [CommRing R] {F G : Shv R} (f : F ⟶ G) (n : ℕ) {U : Scheme.{0}}
    (x : Sec F U) : Sec.map (n • f) x = n • Sec.map f x := by sorry
