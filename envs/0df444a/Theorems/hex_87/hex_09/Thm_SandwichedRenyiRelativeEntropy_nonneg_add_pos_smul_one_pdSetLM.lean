-- Prove2me | Theorems.hex_87.hex_09.Thm_SandwichedRenyiRelativeEntropy_nonneg_add_pos_smul_one_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.nonneg_add_pos_smul_one_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:54:21.726734+00:00
-- url     : https://prove2.me/theorems/8709ac8a-0c2e-571f-a397-7bc67d36967a
-- title:
--   Sandwiched Renyi Relative Entropy: nonneg add pos smul one pd Set LM
-- statement:
--   For non-negative `A` and `ε > 0`, the perturbation `A + ε • 1` is pd.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefinitePerturbation.lean#L42-L46
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefinitePerturbation.lean#L42-L46

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.nonneg_add_pos_smul_one_pdSetLM
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : L ℋ} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    (A + (ε : ℂ) • (1 : L ℋ)) ∈ pdSetLM (ℋ := ℋ) := by sorry
