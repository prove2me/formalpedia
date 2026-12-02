-- Prove2me | Theorems.hex_7a.hex_99.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_apply_starProjection
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.apply_starProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:02.750609+00:00
-- url     : https://prove2.me/theorems/7a996125-9990-581c-899d-0f7f0f03bae1
-- title:
--   Alpha One Support: apply star Projection
-- statement:
--   A supported operator annihilates the discarded component of every vector.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L206-L212
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L206-L212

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
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.apply_starProjection {ρ σ : L H} (hsupp : SupportLE ρ σ) (x : H) :
    ρ ((supportSpace σ).starProjection x) = ρ x := by sorry
