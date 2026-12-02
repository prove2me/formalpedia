-- Prove2me | Theorems.hex_8f.hex_3d.Thm_GlobalTheory_CechBC_lift_comp_lift
-- name    : GlobalTheory.CechBC.lift_comp_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:11.656455+00:00
-- url     : https://prove2.me/theorems/8f3d5331-215b-525d-96ee-9a55aae8270d
-- title:
--   Cech BC: lift comp lift
-- statement:
--   The Cech BC construction uses the lift comp lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechNerveBaseChangeIsPullback.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechNerveBaseChangeIsPullback.lean#L38-L53

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CechBC
universe v u

theorem GlobalTheory.CechBC.lift_comp_lift {C : Type u} [Category.{v} C] {Y X Y' X' : C}
    {a : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {b : X' ⟶ X} (w : a ≫ f = f' ≫ b) (n : ℕ)
    [HasWidePullback X' (fun _ : Fin (n + 1) => Y') (fun _ => f')]
    [HasWidePullback X (fun _ : Fin (n + 1) => Y) (fun _ => f)] {T : C}
    (g : T ⟶ X') (e : Fin (n + 1) → (T ⟶ Y')) (he : ∀ i, e i ≫ f' = g)
    (g₂ : T ⟶ X) (e₂ : Fin (n + 1) → (T ⟶ Y)) (he₂ : ∀ i, e₂ i ≫ f = g₂)
    (hg : g ≫ b = g₂) (hh : ∀ i, e i ≫ a = e₂ i) :
    WidePullback.lift g e he ≫
      WidePullback.lift (WidePullback.base (fun _ : Fin (n + 1) => f') ≫ b)
        (fun i => WidePullback.π (fun _ : Fin (n + 1) => f') i ≫ a)
        (fun i => by rw [Category.assoc, w, ← Category.assoc, WidePullback.π_arrow]) =
      WidePullback.lift g₂ e₂ he₂ := by sorry
