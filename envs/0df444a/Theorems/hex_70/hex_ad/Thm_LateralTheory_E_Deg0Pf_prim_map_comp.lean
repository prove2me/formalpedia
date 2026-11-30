-- Prove2me | Theorems.hex_70.hex_ad.Thm_LateralTheory_E_Deg0Pf_prim_map_comp
-- name    : LateralTheory.E.Deg0Pf.prim_map_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:03.66613+00:00
-- url     : https://prove2.me/theorems/70adbad3-a4e1-5afd-ad48-1689a934f2eb
-- title:
--   Deg0 Pf: prim map comp
-- statement:
--   The Deg0 Pf construction uses the prim map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimMapComp.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimMapComp.lean#L20-L21

import Definitions.hex_00.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_AcycQAPf
import Definitions.hex_82.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_PrimMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.AcycQAPf
open LateralTheory LateralTheory.E LateralTheory.E.Deg0Pf

theorem LateralTheory.E.Deg0Pf.prim_map_comp {q : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (ζ : Prim q A) : (ζ.map f).map g = ζ.map (g.comp f) := by sorry
