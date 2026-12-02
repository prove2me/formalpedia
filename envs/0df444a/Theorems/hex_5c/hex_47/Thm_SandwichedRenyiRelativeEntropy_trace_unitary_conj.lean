-- Prove2me | Theorems.hex_5c.hex_47.Thm_SandwichedRenyiRelativeEntropy_trace_unitary_conj
-- name    : SandwichedRenyiRelativeEntropy.trace_unitary_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:29:26.369148+00:00
-- url     : https://prove2.me/theorems/5c470d42-b832-519c-9503-ad0953494768
-- title:
--   Sandwiched Renyi Relative Entropy: trace unitary conj
-- statement:
--   Trace is invariant under unitary conjugation: Tr(U A U†) = Tr(A).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L599-L605
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L599-L605

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u₄
variable {ℋ : Type u₄} [Qudit ℋ]
open scoped NNReal

theorem SandwichedRenyiRelativeEntropy.trace_unitary_conj (A : L ℋ) (U : unitary (L ℋ)) :
    Tr ((U : L ℋ) * A * (star U : L ℋ)) = Tr A := by sorry
