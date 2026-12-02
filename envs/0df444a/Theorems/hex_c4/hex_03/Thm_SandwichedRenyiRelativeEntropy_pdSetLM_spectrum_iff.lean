-- Prove2me | Theorems.hex_c4.hex_03.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_spectrum_iff
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_spectrum_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:31.641593+00:00
-- url     : https://prove2.me/theorems/c4032630-437e-5c2a-a663-5fda94814cff
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM spectrum iff
-- statement:
--   Membership in `pdSetLM` is equivalent to self-adjointness together with a
--   strictly positive real spectrum.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteCertificates.lean#L58-L66
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteCertificates.lean#L58-L66

import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem SandwichedRenyiRelativeEntropy.pdSetLM_spectrum_iff [Nontrivial ℋ] (A : L ℋ) :
    A ∈ pdSetLM ↔
      IsSelfAdjoint A ∧ spectrum ℝ A ⊆ Set.Ioi 0 := by sorry
