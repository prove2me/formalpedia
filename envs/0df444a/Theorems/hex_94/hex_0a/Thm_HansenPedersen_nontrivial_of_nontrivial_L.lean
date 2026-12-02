-- Prove2me | Theorems.hex_94.hex_0a.Thm_HansenPedersen_nontrivial_of_nontrivial_L
-- name    : HansenPedersen.nontrivial_of_nontrivial_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:48.666335+00:00
-- url     : https://prove2.me/theorems/940af76f-e7f9-5055-a1c4-111f7778b8ce
-- title:
--   Hansen Pedersen: nontrivial of nontrivial L
-- statement:
--   Nontriviality of the operator algebra forces nontriviality of its Hilbert
--   space.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L57-L63
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L57-L63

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

theorem HansenPedersen.nontrivial_of_nontrivial_L
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial (L K)] :
    Nontrivial K := by sorry
