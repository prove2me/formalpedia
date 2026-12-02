-- Prove2me | Theorems.hex_88.hex_66.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_sandwichedQuasi_re_one
-- name    : SandwichedRenyiRelativeEntropy.hasDerivAt_sandwichedQuasi_re_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:45:03.787594+00:00
-- url     : https://prove2.me/theorems/8866b5a1-52b1-5c15-ad72-8e283ce83eab
-- title:
--   Sandwiched Renyi Relative Entropy: has Deriv At sandwiched Quasi re one
-- statement:
--   The derivative at `α = 1` of the real quasi-entropy
--       `α ↦ Re Tr((σ^{(1−α)/(2α)} ρ σ^{(1−α)/(2α)})^α)` is `Re Tr(ρ (log ρ −
--         log σ))`.
--
--       Assembled from Part A (`hasDerivAt_partA`) and Part B (`hasDerivAt_partB`):
--       the quasi-entropy splits as `(Q − Tr K) + Tr K`, whose derivatives are
--       `Re Tr(ρ log ρ)` and `−Re Tr(ρ log σ)`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L432-L468
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L432-L468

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

theorem SandwichedRenyiRelativeEntropy.hasDerivAt_sandwichedQuasi_re_one
    {ρ σ : L ℋ} (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    HasDerivAt (fun α => (sandwichedQuasi α ρ σ).re)
      (Tr (((ρ.toContinuousLinearMap *
        (CFC.log ρ.toContinuousLinearMap - CFC.log σ.toContinuousLinearMap) : B ℋ) : L
          ℋ))).re 1
          := by sorry
