-- Prove2me | Theorems.hex_91.hex_a6.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_nn_eventually_eq_real_of_support
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.nn_eventually_eq_real_of_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:18.341163+00:00
-- url     : https://prove2.me/theorems/91a6a070-81dc-55f5-9721-3d582b86553f
-- title:
--   Alpha One Support: nn eventually eq real of support
-- statement:
--   Equality holds on a two-sided punctured neighborhood, including alpha > 1.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L140-L146
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L140-L146

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.nn_eventually_eq_real_of_support {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    ∀ᶠ α : ℝ in 𝓝[≠] (1 : ℝ),
      sandwichedRenyiDivNN α ρ σ = (sandwichedRenyiDiv α ρ σ : EReal) := by sorry
