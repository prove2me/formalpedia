-- Prove2me | Theorems.hex_6f.hex_09.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_comp
-- name    : LateralTheory.KummerTheory.AlgExtPf.eqv_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:21:54.218136+00:00
-- url     : https://prove2.me/theorems/6f09690f-17e1-5156-a823-f2022ddc8320
-- title:
--   Alg Ext Pf: eqv comp
-- statement:
--   The Alg Ext Pf construction uses the eqv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L10-L13

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AlgExtPf
variable {R : Type} [CommRing R] (F : Shv R)

theorem LateralTheory.KummerTheory.AlgExtPf.eqv_comp {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} (hf : Eqv R f F) (hg : Eqv R g F) :
    Eqv R (f ≫ g) F := by sorry
