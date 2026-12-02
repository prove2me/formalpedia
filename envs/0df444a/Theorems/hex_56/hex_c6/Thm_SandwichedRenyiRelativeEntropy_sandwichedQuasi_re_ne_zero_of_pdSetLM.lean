-- Prove2me | Theorems.hex_56.hex_c6.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_ne_zero_of_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.sandwichedQuasi_re_ne_zero_of_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:40:36.82015+00:00
-- url     : https://prove2.me/theorems/56c6f955-6ba7-5a6a-9e9a-b1c2c3868eee
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Quasi re ne zero of pd Set LM
-- statement:
--   For positive-definite `ρ, σ` (in `pdSetLM`), the quasi-entropy is non-zero: `σ^β ρ σ^β`
--       is a product of units (hence a unit, hence `≠ 0`), so by `sandwichedQuasi_re_eq_zero_iff`
--       its `Q_α.re ≠ 0`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L140-L151
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L140-L151

import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedQuasi_re_ne_zero_of_pdSetLM
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα0 : 0 < α) {ρ σ : L ℋ}
    (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    (sandwichedQuasi α ρ σ).re ≠ 0 := by sorry
