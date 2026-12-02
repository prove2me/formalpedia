-- Prove2me | Theorems.hex_50.hex_64.Thm_VonNeumann_traceOutLeft_faithful_mix
-- name    : VonNeumann.traceOutLeft_faithful_mix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:32.459724+00:00
-- url     : https://prove2.me/theorems/5064b974-dfa3-5f75-9579-3a1104f3121d
-- title:
--   Von Neumann: trace Out Left faithful mix
-- statement:
--   Left-partial-trace counterpart of `traceOutRight_faithful_mix`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L256-L266
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L256-L266

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]

theorem VonNeumann.traceOutLeft_faithful_mix
    (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) (c lam : ℝ) :
    QuantumChannel.traceOutLeft
        (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1) =
      ((1 - lam : ℝ) : ℂ) • QuantumChannel.traceOutLeft ρ +
        ((lam * (c * (Module.finrank ℂ ℋ₁ : ℝ)) : ℝ) : ℂ) • 1 := by sorry
