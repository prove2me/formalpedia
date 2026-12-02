-- Prove2me | Theorems.hex_7e.hex_a2.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_unitary_conj
-- name    : SandwichedRenyiRelativeEntropy.sandwichedQuasi_unitary_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:29:26.674175+00:00
-- url     : https://prove2.me/theorems/7ea2d0fc-7f6c-54f0-9dbe-f73f9a5dceb2
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Quasi unitary conj
-- statement:
--   Unitary invariance of sandwichedQuasi:
--       Q_α(U ρ U†‖U σ U†) = Q_α(ρ‖σ).
--
--   Source: arXiv:1306.3142v4, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L634-L648
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L634-L648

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

theorem SandwichedRenyiRelativeEntropy.sandwichedQuasi_unitary_conj (α : ℝ) (ρ σ : L ℋ) (U : unitary (L ℋ)) :
    sandwichedQuasi α ((U : L ℋ) * ρ * (star U : L ℋ))
        ((U : L ℋ) * σ * (star U : L ℋ)) =
      sandwichedQuasi α ρ σ := by sorry
