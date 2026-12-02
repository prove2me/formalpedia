-- Prove2me | Theorems.hex_7e.hex_d7.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_rpow_apply_eq_zero_of_mem_ker
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.rpow_apply_eq_zero_of_mem_ker
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:14.097486+00:00
-- url     : https://prove2.me/theorems/7ed723ea-9436-55ac-a83c-006a35c9e2f9
-- title:
--   Alpha One Support: rpow apply eq zero of mem ker
-- statement:
--   A nonzero real exponent kills a zero eigenvector, of either exponent sign.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L127-L136
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L127-L136

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.rpow_apply_eq_zero_of_mem_ker {A : L H} (hA : 0 ≤ A) {x : H}
    (hx : x ∈ LinearMap.ker A) {t : ℝ} (ht : t ≠ 0) : CFC.rpow A t x = 0 := by sorry
