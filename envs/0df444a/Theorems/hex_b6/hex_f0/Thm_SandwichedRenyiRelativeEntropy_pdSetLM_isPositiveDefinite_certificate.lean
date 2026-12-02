-- Prove2me | Theorems.hex_b6.hex_f0.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_isPositiveDefinite_certificate
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_isPositiveDefinite_certificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:54.70877+00:00
-- url     : https://prove2.me/theorems/b6f04237-e671-5b1d-8fef-83c69271d502
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM is Positive Definite certificate
-- statement:
--   Membership in `pdSetLM` is equivalent to
--   `QuantumState.IsPositiveDefinite`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteCertificates.lean#L34-L47
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteCertificates.lean#L34-L47

import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem SandwichedRenyiRelativeEntropy.pdSetLM_isPositiveDefinite_certificate (A : L ℋ) :
    A ∈ pdSetLM (ℋ := ℋ) ↔ QuantumState.IsPositiveDefinite A := by sorry
