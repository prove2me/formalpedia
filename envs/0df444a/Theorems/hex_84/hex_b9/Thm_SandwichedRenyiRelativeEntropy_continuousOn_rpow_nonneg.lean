-- Prove2me | Theorems.hex_84.hex_b9.Thm_SandwichedRenyiRelativeEntropy_continuousOn_rpow_nonneg
-- name    : SandwichedRenyiRelativeEntropy.continuousOn_rpow_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:55:08.197034+00:00
-- url     : https://prove2.me/theorems/84b91b70-d33d-5f56-80b8-6573c9d8dc7f
-- title:
--   Sandwiched Renyi Relative Entropy: continuous On rpow nonneg
-- statement:
--   For `0 ≤ p`, the map `A ↦ CFC.rpow A p` is continuous on the cone of non-negative
--       operators. (A positive power `x ↦ x^p` is continuous up to `0` in `ℝ≥0`, so unlike the
--       positive-definite version no spectral gap away from `0` is required.)
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/RpowContinuity.lean#L26-L32
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/RpowContinuity.lean#L26-L32

import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u

theorem SandwichedRenyiRelativeEntropy.continuousOn_rpow_nonneg
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦] {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun A : B 𝒦 => CFC.rpow A p)
      {A : B 𝒦 | (0 : B 𝒦) ≤ A} := by sorry
