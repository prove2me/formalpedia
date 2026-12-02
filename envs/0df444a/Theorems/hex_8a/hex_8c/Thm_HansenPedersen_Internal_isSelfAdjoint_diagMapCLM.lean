-- Prove2me | Theorems.hex_8a.hex_8c.Thm_HansenPedersen_Internal_isSelfAdjoint_diagMapCLM
-- name    : HansenPedersen.Internal.isSelfAdjoint_diagMapCLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:56.572304+00:00
-- url     : https://prove2.me/theorems/8a8c0373-0089-517a-8846-6c369adf8ee7
-- title:
--   Internal: is Self Adjoint diag Map CLM
-- statement:
--   If both blocks are self-adjoint, the block-diagonal map is self-adjoint.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L172-L184
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L172-L184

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

theorem HansenPedersen.Internal.isSelfAdjoint_diagMapCLM
    {a : K →L[ℂ] K} {b : L' →L[ℂ] L'}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (diagMapCLM a b) := by sorry
