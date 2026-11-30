-- Prove2me | Theorems.hex_96.hex_89.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_self
-- name    : GroundTheory.Automorphic.FourierWhittaker.partialCoeff_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:37:41.166247+00:00
-- url     : https://prove2.me/theorems/968997f8-0104-541a-a074-c09bb8a51da5
-- title:
--   Fourier Whittaker: partial Coeff self
-- statement:
--   The Fourier Whittaker construction uses the partial Coeff self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L50-L51

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.partialCoeff_self (ϕ : AdelicGLn.AdelicGL K n → ℂ) : partialCoeff ϕ n = ϕ := by sorry
