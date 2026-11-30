-- Prove2me | Theorems.hex_9f.hex_8b.Thm_GroundTheory_Automorphic_FourierWhittaker_hasDerivAt_fourierChar_neg_mul
-- name    : GroundTheory.Automorphic.FourierWhittaker.hasDerivAt_fourierChar_neg_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:13.350009+00:00
-- url     : https://prove2.me/theorems/9f8b4daa-e652-5828-9e60-2ad51ad539b7
-- title:
--   Fourier Whittaker: has Deriv At fourier Char neg mul
-- statement:
--   The Fourier Whittaker construction uses the has Deriv At fourier Char neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L58-L71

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

theorem GroundTheory.Automorphic.FourierWhittaker.hasDerivAt_fourierChar_neg_mul (τ : ℝ) :
    HasDerivAt (fun s : ℝ => (𝐞 (-(s * τ)) : ℂ)) (-2 * π * Complex.I * τ) 0 := by sorry
