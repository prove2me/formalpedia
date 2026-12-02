-- Prove2me | Theorems.hex_7b.hex_67.Thm_SandwichedRenyiRelativeEntropy_maxRelEntropy_norm_monotone
-- name    : SandwichedRenyiRelativeEntropy.maxRelEntropy_norm_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:42:13.666447+00:00
-- url     : https://prove2.me/theorems/7b676160-fdf9-5900-8a67-54b0a1a7387d
-- title:
--   Sandwiched Renyi Relative Entropy: max Rel Entropy norm monotone
-- statement:
--   **Theorem 1 (Frank–Lieb), `α = ∞`, paper form.** For a CPTP map `Φ` and
--       non-negative `ρ, σ` with `SupportLE ρ σ`,
--       `log ‖(Eσ)^{-1/2} (Eρ) (Eσ)^{-1/2}‖ ≤ log ‖σ^{-1/2} ρ σ^{-1/2}‖`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L429-L444
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L429-L444

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.maxRelEntropy_norm_monotone
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    Real.log ‖CFC.rpow (Φ.toFun σ) (-(1/2)) *
      Φ.toFun ρ *
      CFC.rpow (Φ.toFun σ) (-(1/2))‖
      ≤ Real.log ‖CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))‖ := by sorry
