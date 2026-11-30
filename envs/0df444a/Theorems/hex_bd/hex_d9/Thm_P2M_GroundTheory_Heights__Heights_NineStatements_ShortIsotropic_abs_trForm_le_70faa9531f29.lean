-- Prove2me | Theorems.hex_bd.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_abs_trForm_le_70faa9531f29
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_abs_trForm_le_70faa9531f29
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:50.875403+00:00
-- url     : https://prove2.me/theorems/bdd9a7ed-e535-577e-8883-a7d05182c2c8
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic abs tr Form le 70faa9531f29: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic abs tr Form le 70faa9531f29
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic abs tr Form le 70faa9531f29 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic abs tr Form le 70faa9531f29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L162-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L162-L189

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_abs_trForm_le_70faa9531f29 (A : HermDatum Em Ψ N j) {P : Ψ → Matrix (Fin N) (Fin N) ℂ} (hP : A.IsWittPoint P)
    (x y : Fin N → Em) :
    |((trForm Em A.ξ A.H x y : ℚ) : ℝ)| ≤ A.hodgeNorm P x * A.hodgeNorm P y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«abs_trForm_le» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_abs_trForm_le_70faa9531f29
