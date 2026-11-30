-- Prove2me | Theorems.hex_82.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_diagonal_blockGL
-- name    : GroundTheory.Automorphic.FourierWhittaker.diagonal_blockGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:40:02.614847+00:00
-- url     : https://prove2.me/theorems/828a1b11-86ed-4fe5-84da-c3b4b739a469
-- title:
--   Fourier Whittaker: diagonal block GL
-- statement:
--   The Fourier Whittaker construction uses the diagonal block GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L146-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L146-L152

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

theorem GroundTheory.Automorphic.FourierWhittaker.diagonal_blockGL {j : ℕ} (hj : j ≤ n) (h : GL (Fin j) K) :
    AdelicGLn.diagonal K n (blockGL hj h) =
      blockGL hj (Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) h) := by sorry
