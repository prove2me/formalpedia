-- Prove2me | Theorems.hex_49.hex_cb.Thm_GlobalTheory_T_spec_widePushout_iso_widePullback_yoneda
-- name    : GlobalTheory.T.spec_widePushout_iso_widePullback_yoneda
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:22.071886+00:00
-- url     : https://prove2.me/theorems/49cb4ffe-a44a-4efa-b16e-fb7a014bc524
-- title:
--   T: spec wide Pushout iso wide Pullback yoneda
-- statement:
--   The T construction uses the spec wide Pushout iso wide Pullback yoneda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecWidePushoutIsoWidePullbackYonedaStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecWidePushoutIsoWidePullbackYonedaStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
import Mathlib
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.spec_widePushout_iso_widePullback_yoneda : ∀ (A B T : Type) [CommRing A] [CommRing B] [CommRing T] (a : A →+* B) (k : ℕ) (ι : Fin (k + 1) → (B →+* T)), (∀ j, (ι j).comp a = (ι 0).comp a) → (∀ (R : Type) [CommRing R] (g : Fin (k + 1) → (B →+* R)), (∀ j, (g j).comp a = (g 0).comp a) → ∃! φ : T →+* R, ∀ j, φ.comp (ι j) = g j) → ∃ e : yoneda.obj (Spec (CommRingCat.of T)) ≅ widePullback (yoneda.obj (Spec (CommRingCat.of A))) (fun _ : Fin (k + 1) => yoneda.obj (Spec (CommRingCat.of B))) (fun _ => yoneda.map (Spec.map (CommRingCat.ofHom a))), ∀ j, e.hom ≫ WidePullback.π _ j = yoneda.map (Spec.map (CommRingCat.ofHom (ι j))) := by sorry
