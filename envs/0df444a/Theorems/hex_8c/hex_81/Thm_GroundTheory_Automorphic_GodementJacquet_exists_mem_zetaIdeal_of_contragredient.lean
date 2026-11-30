-- Prove2me | Theorems.hex_8c.hex_81.Thm_GroundTheory_Automorphic_GodementJacquet_exists_mem_zetaIdeal_of_contragredient
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_mem_zetaIdeal_of_contragredient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:55.103978+00:00
-- url     : https://prove2.me/theorems/8c81cf93-2f35-5db9-a6db-84519f23531e
-- title:
--   Godement Jacquet: exists mem zeta Ideal of contragredient
-- statement:
--   The Godement Jacquet construction uses the exists mem zeta Ideal of contragredient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L358-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L358-L374

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix Polynomial
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
variable [π.IsIrreducible] (hπ : IsAdmissible π) {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
  {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {γ : RatFunc ℂ}
  (hγ : IsGammaFactor F π μ ψ γ)
include hπ hψ hψ1 hγ

theorem GroundTheory.Automorphic.GodementJacquet.exists_mem_zetaIdeal_of_contragredient {R' : RatFunc ℂ}
    (hR' : R' ∈ zetaIdeal (contragredient π) μ) :
    ∃ R ∈ zetaIdeal π μ, dualSubst F R' = γ * R := by sorry
