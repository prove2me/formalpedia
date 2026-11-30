-- Prove2me | Theorems.hex_7b.hex_d5.Thm_GlobalTheory_AdicNatCastNorm_norm_natCast_adicCompletion_le_one
-- name    : GlobalTheory.AdicNatCastNorm.norm_natCast_adicCompletion_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:10:37.689679+00:00
-- url     : https://prove2.me/theorems/7bd54206-5f60-57b1-a438-e774c10bc7b7
-- title:
--   Adic Nat Cast Norm: norm nat Cast adic Completion le one
-- statement:
--   The Adic Nat Cast Norm construction uses the norm nat Cast adic Completion le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NormNatCastAdicCompletionLeOne.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NormNatCastAdicCompletionLeOne.lean#L7-L10

import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_96.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormNatCastAdicCompletionLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AdicNatCastNorm

theorem GlobalTheory.AdicNatCastNorm.norm_natCast_adicCompletion_le_one {F : Type} [inst : Field F] [inst_1 : NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (n : ℕ) :
    ‖(↑n : IsDedekindDomain.HeightOneSpectrum.adicCompletion F v)‖ ≤ (1 : ℝ) := by sorry
