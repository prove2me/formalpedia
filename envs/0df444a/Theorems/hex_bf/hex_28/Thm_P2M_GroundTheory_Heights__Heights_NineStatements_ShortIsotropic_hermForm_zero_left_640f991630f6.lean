-- Prove2me | Theorems.hex_bf.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_zero_left_640f991630f6
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_zero_left_640f991630f6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:08.233781+00:00
-- url     : https://prove2.me/theorems/bf284374-08e3-53ec-9600-7eb35ca50f6f
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic herm Form zero left 640f991630f6: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic herm Form zero left 640f991630
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic herm Form zero left 640f991630f6 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic herm Form zero left 640f991630f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L51-L52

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_zero_left_640f991630f6 (H : Matrix (Fin N) (Fin N) Em) (y : Fin N → Em) : hermForm Em H 0 y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«hermForm_zero_left» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_zero_left_640f991630f6
