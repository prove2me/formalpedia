-- Prove2me | Theorems.hex_8c.hex_26.Thm_SandwichedRenyiRelativeEntropy_continuousAt_quasiIntegrand
-- name    : SandwichedRenyiRelativeEntropy.continuousAt_quasiIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:44:59.58303+00:00
-- url     : https://prove2.me/theorems/8c26ef0b-a70a-598f-9fe8-f383929cb08d
-- title:
--   Sandwiched Renyi Relative Entropy: continuous At quasi Integrand
-- statement:
--   **Joint continuity** at `(1, 1)` of the FTC integrand
--       `(α, s) ↦ Re Tr(K(α)^s · log K(α))`, `K(α) = σ^{(1−α)/(2α)} ρ σ^{(1−α)/(2α)}`.
--       Proved via the exponential representation `K(α)^s = exp(s • log K(α))`
--       (`CFC.rpow_eq_normedSpace_exp_smul_log`): this turns the cfc joint continuity into
--       `(continuity of s • log K(α))` composed with the global continuity of `exp`,
--       using `CFC.continuousOn_log` for the (element) continuity of `log K(α)`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L272-L327
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L272-L327

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.continuousAt_quasiIntegrand {ρ σ : B ℋ}
    (hρ : ρ ∈ pdSet (ℋ := ℋ)) (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    ContinuousAt (fun p : ℝ × ℝ =>
      (Tr ((CFC.rpow (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ
                * CFC.rpow σ ((1 - p.1) / (2 * p.1))) p.2
            * CFC.log (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ
                * CFC.rpow σ ((1 - p.1) / (2 * p.1))) : B ℋ) : L ℋ)).re)
      (1, 1) := by sorry
