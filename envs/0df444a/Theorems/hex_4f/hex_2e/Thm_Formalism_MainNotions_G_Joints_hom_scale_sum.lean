-- Prove2me | Theorems.hex_4f.hex_2e.Thm_Formalism_MainNotions_G_Joints_hom_scale_sum
-- name    : Formalism.MainNotions.G.Joints.hom_scale_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:46:06.542584+00:00
-- url     : https://prove2.me/theorems/4f2eea5e-4ecc-5a97-8ad8-062627361a52
-- title:
--   Joints: hom scale sum
-- statement:
--   The Joints construction uses the hom scale sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1064-L1070
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1064-L1070

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.hom_scale_sum {R B σ : Type*} [CommRing R] [CommRing B] (φ ψ : MvPolynomial σ R →+* B) (u : B) (e : σ → ℕ)
    (hC : ∀ r, φ (C r) = ψ (C r)) (hX : ∀ v, φ (X v) = u ^ e v * ψ (X v)) (F : MvPolynomial σ R) (D : ℕ)
    (hD : ∀ m ∈ F.support, ∑ v ∈ m.support, e v * m v = D) : φ F = u ^ D * ψ F := by sorry
