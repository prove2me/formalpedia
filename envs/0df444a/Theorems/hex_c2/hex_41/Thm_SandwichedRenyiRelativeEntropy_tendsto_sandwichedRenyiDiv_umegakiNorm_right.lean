-- Prove2me | Theorems.hex_c2.hex_41.Thm_SandwichedRenyiRelativeEntropy_tendsto_sandwichedRenyiDiv_umegakiNorm_right
-- name    : SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_umegakiNorm_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:44:59.169155+00:00
-- url     : https://prove2.me/theorems/c241406f-6b8b-5b50-ab24-ebaa3aeefe68
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto sandwiched Renyi Div umegaki Norm right
-- statement:
--   **The `α → 1⁺` limit of the sandwiched Rényi divergence is the normalized
--       Umegaki relative entropy**, for positive-definite `ρ, σ`.
--
--       The limit is `umegakiNorm ρ σ = Tr(ρ(log ρ − log σ)).re / (Tr ρ).re`.
--
--       Fully proven as a difference-quotient limit: with `Q(α) := (Q_α ρ σ).re` and
--       `Q(1) = (Tr ρ).re`, one has
--       `D_α(ρ‖σ) = (log Q(α) − log Q(1)) / (α − 1) = slope (log ∘ Q) 1 α`, and this
--       slope tends to `(log ∘ Q)'(1) = umegakiNorm ρ σ` (by `hasDerivAt_iff_tendsto_slope`,
--       restricted to `𝓝[>] 1`). The single derivative input is
--       `hasDerivAt_sandwichedQuasi_re_one`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L522-L531
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L522-L531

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

theorem SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_umegakiNorm_right
    {ρ σ : L ℋ} (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    Filter.Tendsto (fun α => sandwichedRenyiDiv α ρ σ) (𝓝[>] (1 : ℝ))
      (𝓝 (umegakiNorm ρ σ)) := by sorry
