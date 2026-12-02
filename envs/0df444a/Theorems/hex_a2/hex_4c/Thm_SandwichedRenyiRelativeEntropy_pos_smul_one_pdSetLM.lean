-- Prove2me | Theorems.hex_a2.hex_4c.Thm_SandwichedRenyiRelativeEntropy_pos_smul_one_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.pos_smul_one_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:43:13.653969+00:00
-- url     : https://prove2.me/theorems/a24c0d9c-7af8-5a0e-90ac-3cd1bd73f869
-- title:
--   Sandwiched Renyi Relative Entropy: pos smul one pd Set LM
-- statement:
--   The scalar operator `ε • 1` is positive-definite for `ε > 0` real.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefinitePerturbation.lean#L23-L39
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefinitePerturbation.lean#L23-L39

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.pos_smul_one_pdSetLM
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {ε : ℝ} (hε : 0 < ε) :
    ((ε : ℂ) • (1 : L ℋ)) ∈ pdSetLM (ℋ := ℋ) := by sorry
