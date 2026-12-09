-- Prove2me | Theorems.hex_cd.hex_96.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_exists_retraction
-- name    : Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.exists_retraction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:12:52.133573+00:00
-- url     : https://prove2.me/theorems/cd961967-e7f4-5161-9791-439562e467d2
-- title:
--   Partial Span Projection: exists retraction
-- statement:
--   The Partial Span Projection construction uses the exists retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L13-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L13-L62

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
variable {O : Type} [CommRing O] {σ : Type}

theorem Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.exists_retraction [IsDomain O] [IsPrincipalIdealRing O] (X : Submodule O (MvPolynomial σ O))
    (s : Finset (σ →₀ ℕ)) (hs : ∀ x ∈ X, x.support ⊆ s)
    (hsat : ∀ (c : O) (x : MvPolynomial σ O), c ≠ 0 → c • x ∈ X → x ∈ X) :
    ∃ q : MvPolynomial σ O →ₗ[O] MvPolynomial σ O, (∀ A, q A ∈ X) ∧ ∀ x ∈ X, q x = x := by sorry
