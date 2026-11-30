-- Prove2me | Theorems.hex_8b.hex_aa.Thm_GlobalTheory_CompanionTheory_Ggeo_LocalLift_exists_open_extension
-- name    : GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_open_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:07:10.198819+00:00
-- url     : https://prove2.me/theorems/8baa4699-0a7c-40eb-9d6c-bd8293ced1b3
-- title:
--   Local Lift: exists open extension
-- statement:
--   The Local Lift construction uses the exists open extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionExtendsFromStalkPullback.lean#L158-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionExtendsFromStalkPullback.lean#L158-L164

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

theorem GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_open_extension : ∀ {X Y Z : Scheme.{0}} (π : Y ⟶ X) (p : X) (y₀ : Y), π y₀ = p →
    ∀ (c : Z ⟶ pullback π (X.fromSpecStalk p)) [IsClosedImmersion c] (s : Γ(Z, ⊤)),
    ∃ (W : Y.Opens) (f : Γ(Y, W)), y₀ ∈ W ∧
      ((c ≫ pullback.fst π (X.fromSpecStalk p)).app W).hom f =
        Z.presheaf.map (homOfLE (le_top : (c ≫ pullback.fst π (X.fromSpecStalk p)) ⁻¹ᵁ W ≤ ⊤)).op s := by sorry
