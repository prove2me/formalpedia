-- Prove2me | Theorems.hex_a9.hex_60.Thm_HansenPedersen_isSelfAdjoint_cfcR
-- name    : HansenPedersen.isSelfAdjoint_cfcR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:53.729585+00:00
-- url     : https://prove2.me/theorems/a960b3d4-b927-5bc7-8b81-174919f4d618
-- title:
--   Hansen Pedersen: is Self Adjoint cfc R
-- statement:
--   Real continuous functional calculus always produces a self-adjoint
--   operator.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L67-L73
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L67-L73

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

theorem HansenPedersen.isSelfAdjoint_cfcR
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {f : ℝ → ℝ} {A : L K} :
    IsSelfAdjoint (cfcR (ℋ := K) f A) := by sorry
