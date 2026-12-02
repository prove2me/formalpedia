-- Prove2me | Theorems.hex_86.hex_3e.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_trace_rpow_sub_eq_integral_of_nonneg
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_rpow_sub_eq_integral_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:13.420675+00:00
-- url     : https://prove2.me/theorems/863e622e-ca54-526d-a24c-2e5bfcc964fd
-- title:
--   Alpha One Support: trace rpow sub eq integral of nonneg
-- statement:
--   Local FTC: every exponent on [1, alpha] is positive when alpha > 0.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L243-L256
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L243-L256

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_rpow_sub_eq_integral_of_nonneg {K : B H} (hK : 0 ≤ K)
    {α : ℝ} (hα : 0 < α) :
    (Tr ((CFC.rpow K α : B H) : L H)).re - (Tr (K : L H)).re =
      ∫ s in (1 : ℝ)..α, (Tr ((CFC.rpow K s * CFC.log K : B H) : L H)).re := by sorry
