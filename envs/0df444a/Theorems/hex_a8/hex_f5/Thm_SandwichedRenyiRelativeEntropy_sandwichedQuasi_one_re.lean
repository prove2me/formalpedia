-- Prove2me | Theorems.hex_a8.hex_f5.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_one_re
-- name    : SandwichedRenyiRelativeEntropy.sandwichedQuasi_one_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:45:03.29944+00:00
-- url     : https://prove2.me/theorems/a8f53c89-8f52-5ef4-ab97-cb5feb6114b3
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Quasi one re
-- statement:
--   The quasi-entropy at `α = 1` is `Tr ρ`: the conjugating power
--       `σ^{(1−1)/(2·1)} = σ^0 = 1`, leaving `(1 ρ 1)^1 = ρ`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L107-L117
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L107-L117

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

theorem SandwichedRenyiRelativeEntropy.sandwichedQuasi_one_re (ρ σ : B ℋ) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) :
    (sandwichedQuasi 1 (ρ : L ℋ) (σ : L ℋ)).re =
      (Tr (ρ : L ℋ)).re := by sorry
