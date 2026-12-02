-- Prove2me | Theorems.hex_80.hex_74.Thm_HansenPedersen_Internal_diagMapCLM_sub
-- name    : HansenPedersen.Internal.diagMapCLM_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:56.597077+00:00
-- url     : https://prove2.me/theorems/80745f27-4a10-5e47-8e3d-8bcd86e4029f
-- title:
--   Internal: diag Map CLM sub
-- statement:
--   The block-diagonal map is additive in its blocks: the difference of two
--   block-diagonal maps is the block-diagonal map of the blockwise differences.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L221-L225
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L221-L225

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open HansenPedersen.Internal
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
omit [CompleteSpace K] [CompleteSpace L']

theorem HansenPedersen.Internal.diagMapCLM_sub (a₁ a₂ : K →L[ℂ] K) (b₁ b₂ : L' →L[ℂ] L') :
    diagMapCLM a₁ b₁ - diagMapCLM a₂ b₂ = diagMapCLM (a₁ - a₂) (b₁ - b₂) := by sorry
