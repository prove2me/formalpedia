-- Prove2me | Theorems.hex_cd.hex_95.Thm_HansenPedersen_Internal_offDiagCLM_inj
-- name    : HansenPedersen.Internal.offDiagCLM_inj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:56.584152+00:00
-- url     : https://prove2.me/theorems/cd95a985-dcd1-5b11-939d-b9c4a7e7db99
-- title:
--   Internal: off Diag CLM inj
-- statement:
--   Equality of off-diagonal block maps is equivalent to equality of their two blocks.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L143-L156
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L143-L156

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
omit [CompleteSpace K]

theorem HansenPedersen.Internal.offDiagCLM_inj {a₁ b₁ a₂ b₂ : K →L[ℂ] K}
    (h : offDiagCLM a₁ b₁ = offDiagCLM a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by sorry
