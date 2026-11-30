-- Prove2me | Theorems.hex_64.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_sum_embeddings_f84d54dbcf02
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_sum_embeddings_f84d54dbcf02
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:09.822845+00:00
-- url     : https://prove2.me/theorems/64f6f414-0dc0-5361-b506-95f3910528a1
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic sum embeddings f84d54dbcf02: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic sum embeddings f84d54dbcf02
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic sum embeddings f84d54dbcf02 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic sum embeddings f84d54dbcf02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L115-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L115-L145

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_sum_embeddings_f84d54dbcf02 (A : HermDatum Em Ψ N j) (g : (Em →+* ℂ) → ℝ) :
    ∑ σ : Em →+* ℂ, g σ = ∑ τ, (g (A.emb τ) + g ((starRingEnd ℂ).comp (A.emb τ))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«sum_embeddings» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_sum_embeddings_f84d54dbcf02
