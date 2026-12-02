-- Prove2me | Theorems.hex_b3.hex_8a.Thm_VonNeumann_traceOutRight_map
-- name    : VonNeumann.traceOutRight_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:02.340436+00:00
-- url     : https://prove2.me/theorems/b38addff-d6e2-51ab-8b5a-0050287400c6
-- title:
--   Von Neumann: trace Out Right map
-- statement:
--   The right partial trace of an elementary tensor endomorphism.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/StateTensor.lean#L62-L65
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/StateTensor.lean#L62-L65

import Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
import Definitions.hex_6d.hex_e5.Def_Quantum_QuantumEntropy_VonNeumann_TensorLog
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]

theorem VonNeumann.traceOutRight_map (P : L ℋ₁) (Q : L ℋ₂) :
    QuantumChannel.traceOutRight (TensorProduct.map P Q) = Tr Q • P := by sorry
