-- Prove2me | Theorems.hex_a5.hex_6b.Thm_GroundTheory_Automorphic_FourierWhittaker_vecCoeff_deriv
-- name    : GroundTheory.Automorphic.FourierWhittaker.vecCoeff_deriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:15.213137+00:00
-- url     : https://prove2.me/theorems/a56b0dcb-b90d-504c-a621-0a143d65e4dc
-- title:
--   Fourier Whittaker: vec Coeff deriv
-- statement:
--   The Fourier Whittaker construction uses the vec Coeff deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L73-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L73-L131

import Mathlib
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.vecCoeff_deriv [DecidableEq ι] {f f' : (ι → 𝔸[K]) → ℂ} (hf : Continuous f)
    (hfper : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x) (hf' : Continuous f')
    (hf'per : ∀ ξ ∈ vecLattice K ι, ∀ x, f' (ξ + x) = f' x) (p : ι × BIdx K)
    (hd : ∀ x, HasDerivAt (fun s : ℝ => f (x + torusPt (Pi.single p s))) (f' x) 0) (ξ : ι → K) :
    vecCoeff f' ξ = -2 * π * Complex.I * tau ξ p * vecCoeff f ξ := by sorry
