-- Prove2me | Theorems.hex_65.hex_ac.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_fst_comp
-- name    : LateralTheory.KummerTheory.AlgExtPf.eqv_fst_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:21:54.889035+00:00
-- url     : https://prove2.me/theorems/65ac9445-d1eb-5ed8-8210-7d2a058e9721
-- title:
--   Alg Ext Pf: eqv fst comp
-- statement:
--   The Alg Ext Pf construction uses the eqv fst comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L29-L33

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

theorem LateralTheory.KummerTheory.AlgExtPf.eqv_fst_comp {W X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) (g' : W ⟶ Y)
    (h1 : Eqv R (sch.map (pullback.fst (pullback.snd f g) g')) F) (h2 : Eqv R (sch.map (pullback.fst f g)) F) :
    Eqv R (sch.map (pullback.fst f (g' ≫ g))) F := by sorry
