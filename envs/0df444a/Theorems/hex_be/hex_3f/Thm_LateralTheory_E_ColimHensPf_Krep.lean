-- Prove2me | Theorems.hex_be.hex_3f.Thm_LateralTheory_E_ColimHensPf_Krep
-- name    : LateralTheory.E.ColimHensPf.Krep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:57:07.5043+00:00
-- url     : https://prove2.me/theorems/be3f1223-cf5e-52bf-8116-3ea970e3a990
-- title:
--   Colim Hens Pf: Krep
-- statement:
--   The Colim Hens Pf construction uses the Krep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L66-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L66-L86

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

theorem LateralTheory.E.ColimHensPf.Krep (I : Ideal B) {k : c.pt} (hk : k ∈ I.map (phi β c)) :
    ∃ j, ∃ x : D.obj j, x ∈ I.map (β.app j).hom ∧ (c.ι.app j).hom x = k := by sorry
