-- Prove2me | Theorems.hex_da.hex_64.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDiv_unitary_conj
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_unitary_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:29:24.363156+00:00
-- url     : https://prove2.me/theorems/da64082d-4e30-5f1d-8c4e-1d2540f760c8
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div unitary conj
-- statement:
--   Unitary invariance of sandwiched Rényi relative entropy:
--       D_α(U ρ U†‖U σ U†) = D_α(ρ‖σ).
--
--   Source: arXiv:1306.3142v4, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L654-L659
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L654-L659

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

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_unitary_conj (α : ℝ) (ρ σ : L ℋ) (U : unitary (L ℋ)) :
    sandwichedRenyiDiv α ((U : L ℋ) * ρ * (star U : L ℋ))
        ((U : L ℋ) * σ * (star U : L ℋ)) =
      sandwichedRenyiDiv α ρ σ := by sorry
