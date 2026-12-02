-- Prove2me | Theorems.hex_d0.hex_4d.Thm_SandwichedRenyiRelativeEntropy_umegakiRelEntropyNN_of_supportLE
-- name    : SandwichedRenyiRelativeEntropy.umegakiRelEntropyNN_of_supportLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:54:14.361159+00:00
-- url     : https://prove2.me/theorems/d04d03ee-aa7c-55c2-a65a-0c30dcf3cfae
-- title:
--   Sandwiched Renyi Relative Entropy: umegaki Rel Entropy NN of support LE
-- statement:
--   Under support inclusion, the extended entropy is the real-valued entropy.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneCore.lean#L52-L55
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneCore.lean#L52-L55

import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_42.hex_dd.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.umegakiRelEntropyNN_of_supportLE {ρ σ : L ℋ} (h : SupportLE ρ σ) :
    umegakiRelEntropyNN ρ σ = (umegakiNorm ρ σ : EReal) := by sorry
