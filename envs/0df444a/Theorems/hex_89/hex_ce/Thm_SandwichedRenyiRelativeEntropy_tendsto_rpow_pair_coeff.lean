-- Prove2me | Theorems.hex_89.hex_ce.Thm_SandwichedRenyiRelativeEntropy_tendsto_rpow_pair_coeff
-- name    : SandwichedRenyiRelativeEntropy.tendsto_rpow_pair_coeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:38:44.988991+00:00
-- url     : https://prove2.me/theorems/89ce3257-5e93-547e-be34-b781f8fb88bd
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto rpow pair coeff
-- statement:
--   Along a convergent eigenvalue path, the product of two real rpow coefficients
--   converges at every pair of nonzero limiting eigenvalues.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L290-L313
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L290-L313

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.tendsto_rpow_pair_coeff
    {X ι : Type*} {l : Filter X}
    {μ : ι → ℝ} {ν : X → ι → ℝ} {β : ℝ}
    (hν : ∀ k,
      Filter.Tendsto (fun x => ν x k) l (nhds (μ k)))
    (w : X → ℂ)
    (hw : Filter.Tendsto w l (nhds 1))
    {i j : ι}
    (hi : μ i ≠ 0) (hj : μ j ≠ 0)
    (z : ℂ) :
    Filter.Tendsto
      (fun x =>
        w x *
          ((((ν x i) ^ β * (ν x j) ^ β : ℝ) : ℂ)) *
          z)
      l
      (nhds
        (((((μ i) ^ β * (μ j) ^ β : ℝ) : ℂ)) * z)) := by sorry
