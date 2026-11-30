-- Prove2me | Theorems.hex_d2.hex_f2.Thm_LateralTheory_KummerTheory_MVnatPf_res_res
-- name    : LateralTheory.KummerTheory.MVnatPf.res_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:52.509272+00:00
-- url     : https://prove2.me/theorems/d2f222e2-cdb9-5f55-ad96-3e27f9afbdd8
-- title:
--   MVnat Pf: res res
-- statement:
--   The MVnat Pf construction uses the res res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/MVnatPf.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/MVnatPf.lean#L10-L14

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_33.hex_4e.Def_Development_EtaleCohomology_KummerTheory_MVnatPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.MVnatPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.MVnatPf.res_res {R : Type} [CommRing R] {F : Shv R} {A B C : Scheme.{0}} (g₁ : A ⟶ B) (g₂ : B ⟶ C) (x : Sec F C) :
    Sec.res g₁ (Sec.res g₂ x) = Sec.res (g₁ ≫ g₂) x := by sorry
