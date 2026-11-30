-- Prove2me | Theorems.hex_8d.hex_65.Thm_LateralTheory_CohomologicalPurity_Thom_back_gl
-- name    : LateralTheory.CohomologicalPurity.Thom.back_gl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:22.943112+00:00
-- url     : https://prove2.me/theorems/8d6560b2-5f8b-50c0-a637-5f9235b0551b
-- title:
--   Thom: back gl
-- statement:
--   The Thom construction uses the back gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBMapPf.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBMapPf.lean#L153-L156

import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Definitions.hex_47.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBMapPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.back_gl {A : Type} [CommRing A] {N n : ℕ} (w : ComposableArrows (Vec N 0 (Spec (CommRingCat.of A))) n) :
    ((Functor.const (Fin (n + 1))).obj (SingleObj.star (GL (Fin N) Γ(Spec (CommRingCat.of A), ⊤))) :
      ComposableArrows (SingleObj (GL (Fin N) Γ(Spec (CommRingCat.of A), ⊤))) n) = back w ⋙ Um.toGL N _ := by sorry
