-- Prove2me | Theorems.hex_52.hex_77.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_add_nonneg
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_add_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:43:10.092385+00:00
-- url     : https://prove2.me/theorems/5277fc8c-3176-567f-80b6-bc940922cc77
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM add nonneg
-- statement:
--   Sum of non-negative and positive-definite is positive-definite.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefinitePerturbation.lean#L11-L20
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefinitePerturbation.lean#L11-L20

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.pdSetLM_add_nonneg
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A B : L ℋ} (hA : 0 ≤ A) (hB : B ∈ pdSetLM (ℋ := ℋ)) :
    (A + B) ∈ pdSetLM (ℋ := ℋ) := by sorry
