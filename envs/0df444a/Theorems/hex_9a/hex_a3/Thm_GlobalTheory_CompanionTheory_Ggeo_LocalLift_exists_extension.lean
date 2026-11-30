-- Prove2me | Theorems.hex_9a.hex_a3.Thm_GlobalTheory_CompanionTheory_Ggeo_LocalLift_exists_extension
-- name    : GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_extension
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:59:18.435151+00:00
-- url     : https://prove2.me/theorems/9aa3222c-1f10-53bb-a008-b5cf582cb2a2
-- title:
--   Local Lift: exists extension
-- statement:
--   The Local Lift construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionExtendsFromStalkPullback.lean#L70-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionExtendsFromStalkPullback.lean#L70-L156

import Mathlib
import Definitions.hex_27.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.LocalLift

theorem GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_extension {X Y Z P : Scheme.{0}} (π : Y ⟶ X) (p : X) (y₀ : Y) (hy : π y₀ = p)
    (fst : P ⟶ Y) (snd : P ⟶ Spec (X.presheaf.stalk p))
    (H : IsPullback fst snd π (X.fromSpecStalk p)) (c : Z ⟶ P) [IsClosedImmersion c]
    (s : Γ(Z, ⊤)) :
    ∃ (W : Y.Opens) (f : Γ(Y, W)), y₀ ∈ W ∧ ((c ≫ fst).app W).hom f =
      Z.presheaf.map (homOfLE (le_top : (c ≫ fst) ⁻¹ᵁ W ≤ ⊤)).op s := by sorry
