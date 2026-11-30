-- Prove2me | Theorems.hex_81.hex_ce.Thm_P2M_LateralTheory_KummerTheory_LHCut_bcMap_comp__46452daa9087
-- name    : P2M_LateralTheory_KummerTheory_LHCut_bcMap_comp__46452daa9087
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:07.753826+00:00
-- url     : https://prove2.me/theorems/81cecb80-dab2-5afc-8c35-9d9bf1c8e119
-- title:
--   P2 M Lateral Theory Kummer Theory LHCut bc Map comp  46452daa9087: P2 M Lateral Theory Kummer Theory LHCut bc Map comp  46452daa9087
-- statement:
--   The P2 M Lateral Theory Kummer Theory LHCut bc Map comp  46452daa9087 construction uses the P2 M Lateral Theory Kummer Theory LHCut bc Map comp  46452daa9087 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CokAffPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CokAffPf.lean#L8-L13

import Definitions.hex_72.hex_8d.Def_Development_EtaleCohomology_KummerTheory_LocCokPf
import Definitions.hex_6b.hex_96.Def_Development_EtaleCohomology_KummerTheory_CokAffPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem P2M_LateralTheory_KummerTheory_LHCut_bcMap_comp__46452daa9087 {X : Scheme.{0}} {R A B C : CommRingCat.{0}} (p : X ⟶ Spec R) (f : R ⟶ A) (g : R ⟶ B) (g' : R ⟶ C)
    (h : A ⟶ B) (h' : B ⟶ C) (e : f ≫ h = g) (e' : g ≫ h' = g') :
    bcMap p g g' h' e' ≫ bcMap p f g h e = bcMap p f g' (h ≫ h') (by rw [← Category.assoc, e, e']) := by sorry

alias «LateralTheory».«KummerTheory».«LHCut».«bcMap_comp'» := P2M_LateralTheory_KummerTheory_LHCut_bcMap_comp__46452daa9087
