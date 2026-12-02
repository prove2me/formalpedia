-- Prove2me | Theorems.hex_83.hex_c6.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_star_conjugate
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_star_conjugate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:41.624033+00:00
-- url     : https://prove2.me/theorems/83c6a0cc-e884-5f2d-a403-66ad89531928
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM star conjugate
-- statement:
--   The Sandwiched Renyi Relative Entropy construction uses the pd Set LM star conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/TracePositiveDefinite.lean#L29-L33
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/TracePositiveDefinite.lean#L29-L33

import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open LiebAndoTrace GeneralizedPerspectiveFunction
universe u''
variable {ℋ : Type u''} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.pdSetLM_star_conjugate {A B : L ℋ} (hA : A ∈ pdSetLM (ℋ := ℋ)) (hB : IsUnit B) :
    star B * A * B ∈ pdSetLM (ℋ := ℋ) := by sorry
