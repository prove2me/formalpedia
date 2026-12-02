-- Prove2me | Theorems.hex_4f.hex_db.Thm_GeneralizedPerspectiveFunction_isStrictlyPositive_of_pdSet
-- name    : GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:22.73618+00:00
-- url     : https://prove2.me/theorems/4fdb219e-09b3-5e14-8b26-4b3d339d4cf7
-- title:
--   Generalized Perspective Function: is Strictly Positive of pd Set
-- statement:
--   A `pdSet` operator is strictly positive (nonnegative and a unit).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/BridgeCertificates.lean#L43-L44
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/BridgeCertificates.lean#L43-L44

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
set_option autoImplicit true
open GeneralizedPerspectiveFunction
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet {σ : B ℋ} (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    IsStrictlyPositive σ := by sorry
