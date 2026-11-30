-- Prove2me | Theorems.hex_80.hex_23.Thm_GroundTheory_Automorphic_FourierWhittaker_vecCoeff_iterDeriv
-- name    : GroundTheory.Automorphic.FourierWhittaker.vecCoeff_iterDeriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:13.125159+00:00
-- url     : https://prove2.me/theorems/8023eef0-5d89-5eb9-9a2b-65cda8fac701
-- title:
--   Fourier Whittaker: vec Coeff iter Deriv
-- statement:
--   The Fourier Whittaker construction uses the vec Coeff iter Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L163-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L163-L173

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

theorem GroundTheory.Automorphic.FourierWhittaker.vecCoeff_iterDeriv [DecidableEq ι] (F : List (ι × BIdx K) → (ι → 𝔸[K]) → ℂ)
    (hc : ∀ l, Continuous (F l)) (hper : ∀ l, ∀ ξ ∈ vecLattice K ι, ∀ x, F l (ξ + x) = F l x)
    (hd : ∀ l p x, HasDerivAt (fun s : ℝ => F l (x + torusPt (Pi.single p s))) (F (p :: l) x) 0)
    (l : List (ι × BIdx K)) (ξ : ι → K) :
    vecCoeff (F l) ξ = (l.map fun p => -2 * π * Complex.I * tau ξ p).prod * vecCoeff (F []) ξ := by sorry
