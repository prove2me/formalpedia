-- Prove2me | Theorems.hex_d0.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_eq_zero_of_short_781cd913c8dc
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_eq_zero_of_short_781cd913c8dc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:51.260579+00:00
-- url     : https://prove2.me/theorems/d0b96890-2f1e-563d-84fe-c4d65fda2083
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic herm Form eq zero of short 781cd913c8dc: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic herm Form eq zero of sh
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic herm Form eq zero of short 781cd913c8dc construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic herm Form eq zero of short 781cd913c8dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L219-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L219-L264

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_eq_zero_of_short_781cd913c8dc (A : HermDatum Em Ψ N j) {P : Ψ → Matrix (Fin N) (Fin N) ℂ}
    (hP : A.IsWittPoint P) {vr : ℝ} (hvr : IntegralBasisBound Em vr) {v w : Fin N → Em} (hv : v ∈ A.L)
    (hw : w ∈ A.L) (hvs : A.hodgeNorm P v < (Real.sqrt vr)⁻¹) (hws : A.hodgeNorm P w < (Real.sqrt vr)⁻¹) :
    hermForm Em A.H v w = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«hermForm_eq_zero_of_short» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_eq_zero_of_short_781cd913c8dc
