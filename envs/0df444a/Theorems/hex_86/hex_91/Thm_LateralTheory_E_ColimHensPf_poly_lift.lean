-- Prove2me | Theorems.hex_86.hex_91.Thm_LateralTheory_E_ColimHensPf_poly_lift
-- name    : LateralTheory.E.ColimHensPf.poly_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:57:05.959303+00:00
-- url     : https://prove2.me/theorems/8691adbc-4878-5d3d-a0dc-5a2dbe7dae98
-- title:
--   Colim Hens Pf: poly lift
-- statement:
--   The Colim Hens Pf construction uses the poly lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L101-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L101-L117

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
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
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
variable {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
  (β : (Functor.const J).obj (CommRingCat.of B) ⟶ D) {c : Cocone D}
variable (hc : IsColimit c)
include hc

theorem LateralTheory.E.ColimHensPf.poly_lift (g : Polynomial c.pt) : ∃ j, g ∈ Polynomial.lifts (c.ι.app j).hom := by sorry
