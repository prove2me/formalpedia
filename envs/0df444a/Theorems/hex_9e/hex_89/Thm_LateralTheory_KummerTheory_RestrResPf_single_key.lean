-- Prove2me | Theorems.hex_9e.hex_89.Thm_LateralTheory_KummerTheory_RestrResPf_single_key
-- name    : LateralTheory.KummerTheory.RestrResPf.single_key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:07.798131+00:00
-- url     : https://prove2.me/theorems/9e892d5f-cb51-52cf-ac84-99350a323f44
-- title:
--   Restr Res Pf: single key
-- statement:
--   The Restr Res Pf construction uses the single key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RestrResPf.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RestrResPf.lean#L20-L26

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_72.hex_e9.Def_Development_EtaleCohomology_KummerTheory_RestrResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RestrResPf

theorem LateralTheory.KummerTheory.RestrResPf.single_key (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (F : Shv S) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((restr φ).obj F)).inv ≫
      ((HomologicalComplex.singleMapHomologicalComplex (restr φ) (ComplexShape.up ℤ) 0).inv.app F).f 0 =
    (restr φ).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).inv := by sorry
