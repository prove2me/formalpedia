-- Prove2me | Theorems.hex_c2.hex_35.Thm_GroundTheory_Automorphic_FourierWhittaker_mulVec_map_inv
-- name    : GroundTheory.Automorphic.FourierWhittaker.mulVec_map_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:37:41.971812+00:00
-- url     : https://prove2.me/theorems/c235220e-0e59-5e0d-917a-8b96dbf0b9d1
-- title:
--   Fourier Whittaker: mul Vec map inv
-- statement:
--   The Fourier Whittaker construction uses the mul Vec map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L160-L164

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

theorem GroundTheory.Automorphic.FourierWhittaker.mulVec_map_inv {j : ℕ} (h : GL (Fin j) K) (x : Fin j → 𝔸[K]) :
    ((((Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) h)⁻¹ : GL (Fin j) 𝔸[K])) :
      Matrix (Fin j) (Fin j) 𝔸[K]).mulVec x = matVec ((h⁻¹ : GL (Fin j) K) : Matrix (Fin j) (Fin j) K) x := by sorry
