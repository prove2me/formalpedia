-- Prove2me | Theorems.hex_a0.hex_a8.Thm_SandwichedRenyiRelativeEntropy_supportLE_map_of_cptp
-- name    : SandwichedRenyiRelativeEntropy.supportLE_map_of_cptp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:50:14.385453+00:00
-- url     : https://prove2.me/theorems/a0a873de-5a02-5c2f-93ed-23f3b1ea160d
-- title:
--   Sandwiched Renyi Relative Entropy: support LE map of cptp
-- statement:
--   Positive maps preserve the support inclusion: if `supp ρ ⊂ supp σ` and `Φ` is
--       completely positive, then `supp (Φ ρ) ⊂ supp (Φ σ)`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/FaithfulApproximation.lean#L30-L46
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/FaithfulApproximation.lean#L30-L46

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

theorem SandwichedRenyiRelativeEntropy.supportLE_map_of_cptp
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (h : SupportLE ρ σ) :
    SupportLE (Φ.toFun ρ) (Φ.toFun σ) := by sorry
