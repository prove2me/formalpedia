-- Prove2me | Theorems.hex_4f.hex_9c.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_diagonal_blockGL
-- name    : GroundTheory.Automorphic.FourierWhittaker.partialCoeff_diagonal_blockGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:37:37.753379+00:00
-- url     : https://prove2.me/theorems/4f9c8c6b-06e0-5a50-a591-c71135f92867
-- title:
--   Fourier Whittaker: partial Coeff diagonal block GL
-- statement:
--   The Fourier Whittaker construction uses the partial Coeff diagonal block GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L203-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L203-L231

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
open AutomorphicForm

theorem GroundTheory.Automorphic.FourierWhittaker.partialCoeff_diagonal_blockGL {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : IsLeftInvariant ϕ) :
    ∀ (m j : ℕ), n - j = m → ∀ (hj : j ≤ n) (h : GL (Fin j) K),
      (IsLastRowUnit (h : Matrix (Fin j) (Fin j) K) ∨ j = n) → ∀ g,
        partialCoeff ϕ j (AdelicGLn.diagonal K n (blockGL hj h) * g) = partialCoeff ϕ j g := by sorry
