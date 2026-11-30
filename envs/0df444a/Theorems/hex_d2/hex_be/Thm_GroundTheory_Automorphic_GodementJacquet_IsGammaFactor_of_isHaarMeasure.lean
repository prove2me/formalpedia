-- Prove2me | Theorems.hex_d2.hex_be.Thm_GroundTheory_Automorphic_GodementJacquet_IsGammaFactor_of_isHaarMeasure
-- name    : GroundTheory.Automorphic.GodementJacquet.IsGammaFactor.of_isHaarMeasure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:53.034989+00:00
-- url     : https://prove2.me/theorems/d2bee00b-ffc1-5274-b0f2-50569751de35
-- title:
--   Is Gamma Factor: of is Haar Measure
-- statement:
--   The Is Gamma Factor construction uses the of is Haar Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L42-L46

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

theorem GroundTheory.Automorphic.GodementJacquet.IsGammaFactor.of_isHaarMeasure {μ ν : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
    [ν.IsHaarMeasure] {ψ : AddChar F Circle} {γ : RatFunc ℂ} (h : IsGammaFactor F π μ ψ γ) :
    IsGammaFactor F π ν ψ γ := by sorry
