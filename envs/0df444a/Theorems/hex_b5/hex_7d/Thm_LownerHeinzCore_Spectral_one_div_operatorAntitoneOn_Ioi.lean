-- Prove2me | Theorems.hex_b5.hex_7d.Thm_LownerHeinzCore_Spectral_one_div_operatorAntitoneOn_Ioi
-- name    : LownerHeinzCore.Spectral.one_div_operatorAntitoneOn_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:16.013277+00:00
-- url     : https://prove2.me/theorems/b57d775e-fb3f-57d3-bc9a-74dfc4c70a2e
-- title:
--   Spectral: one div operator Antitone On Ioi
-- statement:
--   Spectral-order version of `LownerHeinzCore.one_div_operatorAntitoneOn_Ioi`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L39-L41
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L39-L41

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_09.hex_c9.Thm_LownerHeinzCore_one_div_operatorAntitoneOn_Ioi

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33
omit [Nontrivial 𝓐]

theorem LownerHeinzCore.Spectral.one_div_operatorAntitoneOn_Ioi :
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ 1 / x) := by sorry
