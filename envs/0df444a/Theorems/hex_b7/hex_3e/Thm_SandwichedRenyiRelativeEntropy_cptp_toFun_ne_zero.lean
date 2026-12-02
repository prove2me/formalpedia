-- Prove2me | Theorems.hex_b7.hex_3e.Thm_SandwichedRenyiRelativeEntropy_cptp_toFun_ne_zero
-- name    : SandwichedRenyiRelativeEntropy.cptp_toFun_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:40:37.460256+00:00
-- url     : https://prove2.me/theorems/b73e853c-7a1a-52c3-a855-3ff910af67e0
-- title:
--   Sandwiched Renyi Relative Entropy: cptp to Fun ne zero
-- statement:
--   A CPTP map cannot send a non-zero non-negative state to zero.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L115-L126
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L115-L126

import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.cptp_toFun_ne_zero
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ : L ℋ} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0) :
    Φ.toFun ρ ≠ 0 := by sorry
