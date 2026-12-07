-- Prove2me | Theorems.hex_9f.hex_c2.Thm_GlobalTheory_CompanionTheory_SphericalSpan_heckeAct_rightRep_apply
-- name    : GlobalTheory.CompanionTheory.SphericalSpan.heckeAct_rightRep_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:16.137682+00:00
-- url     : https://prove2.me/theorems/9fc2f4a8-59cf-5b90-a3bd-95277042ed2e
-- title:
--   Spherical Span: hecke Act right Rep apply
-- statement:
--   The Spherical Span construction uses the hecke Act right Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerSphericalSpan.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerSphericalSpan.lean#L32-L36

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalSpan
open GroundTheory.Automorphic.HeckeAlgebra GroundTheory.Automorphic.Spherical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]

theorem GlobalTheory.CompanionTheory.SphericalSpan.heckeAct_rightRep_apply {a : GL (Fin n) F → ℂ}
    (ha : a ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ) {f : GL (Fin n) F → ℂ}
    (hf : f ∈ smoothVectors (rightRep (GL (Fin n) F))) (g : GL (Fin n) F) :
    heckeAct μ (rightRep (GL (Fin n) F)) a f g = ∫ x, a x * f (g * x) ∂μ := by sorry
