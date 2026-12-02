-- Prove2me | Theorems.hex_4d.hex_15.Thm_SandwichedRenyiRelativeEntropy_tendsto_faithfulApprox
-- name    : SandwichedRenyiRelativeEntropy.tendsto_faithfulApprox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:54:31.137593+00:00
-- url     : https://prove2.me/theorems/4d153ab7-69b3-55e6-8809-52c346c60d1a
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto faithful Approx
-- statement:
--   `F_λ X → Φ X` as `λ → 0+`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/FaithfulApproximation.lean#L317-L354
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/FaithfulApproximation.lean#L317-L354

import Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_10.hex_b8.Def_Quantum_QuantumEntropy_Common_TraceReCore
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.tendsto_faithfulApprox
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦) (X : L ℋ) :
    Filter.Tendsto
      (fun (lam : {l : ℝ // 0 < l ∧ l ≤ 1}) =>
        (faithfulApprox Φ lam.val lam.property.1.le lam.property.2).toFun X)
      (Filter.comap (fun lam : {l : ℝ // 0 < l ∧ l ≤ 1} => lam.val)
        (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (Φ.toFun X)) := by sorry
