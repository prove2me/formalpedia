-- Prove2me | Theorems.hex_6b.hex_e0.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_colGL
-- name    : GroundTheory.Automorphic.FourierWhittaker.continuous_colGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:38.300137+00:00
-- url     : https://prove2.me/theorems/6be0d92d-7084-5ee3-9d74-ae42e7102aa1
-- title:
--   Fourier Whittaker: continuous col GL
-- statement:
--   The Fourier Whittaker construction uses the continuous col GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L58-L77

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

theorem GroundTheory.Automorphic.FourierWhittaker.continuous_colGL (k : ℕ) :
    Continuous fun x : Fin k → 𝔸[K] => (colGL (n := n) k x : AdelicGLn.AdelicGL K n) := by sorry
