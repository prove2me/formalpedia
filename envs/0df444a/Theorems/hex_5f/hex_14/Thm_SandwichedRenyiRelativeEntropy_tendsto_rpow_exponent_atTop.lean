-- Prove2me | Theorems.hex_5f.hex_14.Thm_SandwichedRenyiRelativeEntropy_tendsto_rpow_exponent_atTop
-- name    : SandwichedRenyiRelativeEntropy.tendsto_rpow_exponent_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:42:13.400447+00:00
-- url     : https://prove2.me/theorems/5f145a79-b467-59a4-9349-81235a925077
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto rpow exponent at Top
-- statement:
--   Exponent continuity at the linear-map endpoint.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L339-L362
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L339-L362

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.tendsto_rpow_exponent_atTop {σ : L ℋ} (hσ : 0 ≤ σ) :
    Filter.Tendsto (fun α : ℝ => CFC.rpow σ ((1 - α) / (2 * α))) Filter.atTop
      (nhds (CFC.rpow σ (-(1/2)))) := by sorry
