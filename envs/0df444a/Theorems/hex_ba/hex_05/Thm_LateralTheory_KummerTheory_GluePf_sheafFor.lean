-- Prove2me | Theorems.hex_ba.hex_05.Thm_LateralTheory_KummerTheory_GluePf_sheafFor
-- name    : LateralTheory.KummerTheory.GluePf.sheafFor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:26:15.878557+00:00
-- url     : https://prove2.me/theorems/ba058894-7b19-57d8-84b5-5f4be787bac7
-- title:
--   Glue Pf: sheaf For
-- statement:
--   The Glue Pf construction uses the sheaf For property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GluePf.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GluePf.lean#L26-L33

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.GluePf

theorem LateralTheory.KummerTheory.GluePf.sheafFor {R : Type} [CommRing R] (G : Shv R) {W U V X : Scheme.{0}} (a : W ⟶ U) (b : W ⟶ V)
    (f : U ⟶ X) (g : V ⟶ X) (h : LateralTheory.KummerTheory.ContCut.IsMV a b f g) :
    Presieve.IsSheafFor (G.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R)))
      (Presieve.ofArrows (pc U V) (pm f g)) := by sorry
