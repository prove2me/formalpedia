-- Prove2me | Theorems.hex_9f.hex_e3.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_self_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.sandwichedQuasi_self_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:30:49.933718+00:00
-- url     : https://prove2.me/theorems/9fe3ec75-b1ba-5440-b316-295d59dac224
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Quasi self pd Set LM
-- statement:
--   For any positive-definite operator `τ` and any nonzero exponent `α`,
--       `sandwichedQuasi α τ τ = Tr τ`. In particular, for a density operator
--       (`Tr τ = 1`) this gives `Q_α(τ‖τ) = 1`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean#L111-L138
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean#L111-L138

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Definitions.hex_7e.hex_7a.Def_Quantum_QuantumEntropy_SandwichedRenyi_PositiveDefiniteLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.sandwichedQuasi_self_pdSetLM
    {α : ℝ} (hα_ne : α ≠ 0) {τ : L ℋ} (hτ : τ ∈ pdSetLM (ℋ := ℋ)) :
    sandwichedQuasi α τ τ = Tr τ := by sorry
