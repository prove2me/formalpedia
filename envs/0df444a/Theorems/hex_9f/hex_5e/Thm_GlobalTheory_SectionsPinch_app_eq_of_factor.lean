-- Prove2me | Theorems.hex_9f.hex_5e.Thm_GlobalTheory_SectionsPinch_app_eq_of_factor
-- name    : GlobalTheory.SectionsPinch.app_eq_of_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:12.735977+00:00
-- url     : https://prove2.me/theorems/9f5eafda-8aff-4e95-a206-40d99c605413
-- title:
--   Sections Pinch: app eq of factor
-- statement:
--   The Sections Pinch construction uses the app eq of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppEqOfFactor.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppEqOfFactor.lean#L8-L35

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.SectionsPinch

theorem GlobalTheory.SectionsPinch.app_eq_of_factor {X Y : Scheme.{0}} {A : CommRingCat.{0}} (κ : Spec A ⟶ Y) [IsOpenImmersion κ]
    (j : X ⟶ Y) (O : X.Opens) (q : A ⟶ Γ(X, O)) (hO : j ⁻¹ᵁ κ.opensRange = O)
    (hfac : O.ι ≫ j = (O.toSpecΓ ≫ Spec.map q) ≫ κ) :
    j.app κ.opensRange ≫ X.presheaf.map (homOfLE hO.ge).op =
      κ.appLE κ.opensRange ⊤ (fun x _ ↦ ⟨x, rfl⟩) ≫ (Scheme.ΓSpecIso A).hom ≫ q := by sorry
