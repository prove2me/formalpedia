-- Prove2me | Theorems.hex_59.hex_d8.Thm_UpperTheory_Cb_RestrictionCovers_nat_sq
-- name    : UpperTheory.Cb.RestrictionCovers.nat_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:04:25.225119+00:00
-- url     : https://prove2.me/theorems/59d863a8-d0d1-5dad-9ecb-d2a13337491a
-- title:
--   Restriction Covers: nat sq
-- statement:
--   The Restriction Covers construction uses the nat sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/CechLevelIsoSigmaIntersectionsOfCoprod.lean#L165-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/CechLevelIsoSigmaIntersectionsOfCoprod.lean#L165-L186

import Mathlib
import Definitions.hex_bd.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_CechYoneda
import Definitions.hex_84.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CechLevelIsoSigmaIntersectionsOfCoprod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UpperTheory UpperTheory.Cb UpperTheory.Cb.RestrictionCovers
open LateralTheory.E.CechSigmaProof LateralTheory.E.CechSigma_xy1Pf_Lev

theorem UpperTheory.Cb.RestrictionCovers.nat_sq {Y X : Scheme.{0}} (g : Y ⟶ X) (O : X.Opens) {ι : Type} (V : ι → X.Opens)
    (hV : ∀ j, V j ≤ O) (n : ℕ)
    (hW : ∀ (j : Fin (n + 1) → ι) x, x ∈ (⨅ k, V (j k)) ↔ ∀ k, x ∈ V (j k))
    (hW' : ∀ (j : Fin (n + 1) → ι) x, x ∈ g ⁻¹ᵁ (⨅ k, V (j k)) ↔ ∀ k, x ∈ g ⁻¹ᵁ V (j k)) :
    Limits.Sigma.desc (cmp (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j) (fun j => pre_le g (hV j)) _ hW') ≫
        wpMap (sqS g O V hV) n =
      Limits.Sigma.map (fun j : Fin (n + 1) → ι => g ∣_ (⨅ k, V (j k))) ≫
        Limits.Sigma.desc (cmp O V hV _ hW) := by sorry
