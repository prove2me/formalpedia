-- Prove2me | Theorems.hex_70.hex_63.Thm_P2M_LateralTheory_KummerTheory_FivePf_nat__6e1723f96b8f
-- name    : P2M_LateralTheory_KummerTheory_FivePf_nat__6e1723f96b8f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:02.043863+00:00
-- url     : https://prove2.me/theorems/706335a6-d891-5840-94a7-1d31d57aaed5
-- title:
--   P2 M Lateral Theory Kummer Theory Five Pf nat  6e1723f96b8f: P2 M Lateral Theory Kummer Theory Five Pf nat  6e1723f96b8f
-- statement:
--   The P2 M Lateral Theory Kummer Theory Five Pf nat  6e1723f96b8f construction uses the P2 M Lateral Theory Kummer Theory Five Pf nat  6e1723f96b8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L27-L29

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_d9.hex_b7.Def_Development_EtaleCohomology_KummerTheory_FivePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FivePf
open LateralTheory.KummerTheory.ContCut
variable {K : Type 1} [Category.{0} K]
variable {J : Type} [SmallCategory J] {D : J ⥤ K}

theorem P2M_LateralTheory_KummerTheory_FivePf_nat__6e1723f96b8f {F G : K ⥤ AddCommGrpCat.{1}} (α : F ⟶ G) (c : Cocone D) (j : J) (x : F.obj (D.obj j)) :
    (α.app c.pt).hom ((F.map (c.ι.app j)).hom x) = (G.map (c.ι.app j)).hom ((α.app (D.obj j)).hom x) := by sorry

alias «LateralTheory».«KummerTheory».«FivePf».«natι» := P2M_LateralTheory_KummerTheory_FivePf_nat__6e1723f96b8f
