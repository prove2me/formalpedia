-- Prove2me | Theorems.hex_9b.hex_36.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_trace_lift
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:06.640154+00:00
-- url     : https://prove2.me/theorems/9b36840a-5e5d-59a0-a213-4dbfb5ef353a
-- title:
--   Alpha One Support: trace lift
-- statement:
--   Extension by zero preserves trace, without any self-adjointness assumption.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L286-L293
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L286-L293

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_lift (σ : L H) (A : L (supportSpace σ)) : Tr (lift σ A) = Tr A := by sorry
