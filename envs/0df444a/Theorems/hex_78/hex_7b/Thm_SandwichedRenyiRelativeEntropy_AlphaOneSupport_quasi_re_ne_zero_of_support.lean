-- Prove2me | Theorems.hex_78.hex_7b.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_quasi_re_ne_zero_of_support
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_re_ne_zero_of_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:02.605732+00:00
-- url     : https://prove2.me/theorems/787bd387-20d2-5cce-9463-85d1a36bf3fe
-- title:
--   Alpha One Support: quasi re ne zero of support
-- statement:
--   Under support inclusion a nonzero PSD input has nonzero quasi-entropy for every alpha > 0.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L90-L129
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L90-L129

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

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_re_ne_zero_of_support {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) {α : ℝ} (hα : 0 < α) :
    (sandwichedQuasi α ρ σ).re ≠ 0 := by sorry
