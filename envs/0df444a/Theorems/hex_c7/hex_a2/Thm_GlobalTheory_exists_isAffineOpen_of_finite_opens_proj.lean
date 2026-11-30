-- Prove2me | Theorems.hex_c7.hex_a2.Thm_GlobalTheory_exists_isAffineOpen_of_finite_opens_proj
-- name    : GlobalTheory.exists_isAffineOpen_of_finite_opens_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:58.303154+00:00
-- url     : https://prove2.me/theorems/c7a28bfc-64da-54aa-a6a4-0a6747b852b8
-- title:
--   Global Theory: exists is Affine Open of finite opens proj
-- statement:
--   The Global Theory construction uses the exists is Affine Open of finite opens proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L705-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L705-L708

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory
variable {G : Type v} [Group G] {X Y Z : Scheme.{u}}

theorem GlobalTheory.exists_isAffineOpen_of_finite_opens_proj {σ : Type*} {A : Type u} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (O : (Proj 𝒜).Opens)
    (s : Set O.toScheme) (hs : s.Finite) :
    ∃ U : O.toScheme.Opens, IsAffineOpen U ∧ s ⊆ U := by sorry
