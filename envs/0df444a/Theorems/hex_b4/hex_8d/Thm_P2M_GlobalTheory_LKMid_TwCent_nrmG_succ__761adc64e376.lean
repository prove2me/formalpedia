-- Prove2me | Theorems.hex_b4.hex_8d.Thm_P2M_GlobalTheory_LKMid_TwCent_nrmG_succ__761adc64e376
-- name    : P2M_GlobalTheory_LKMid_TwCent_nrmG_succ__761adc64e376
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:31.72454+00:00
-- url     : https://prove2.me/theorems/b48d50ab-d16c-5234-91db-192f78106856
-- title:
--   P2 M Global Theory LKMid Tw Cent nrm G succ  761adc64e376: P2 M Global Theory LKMid Tw Cent nrm G succ  761adc64e376
-- statement:
--   The P2 M Global Theory LKMid Tw Cent nrm G succ  761adc64e376 construction uses the P2 M Global Theory LKMid Tw Cent nrm G succ  761adc64e376 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerNormInvariant.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerNormInvariant.lean#L11-L12

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_8d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerNormInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.TwCent
open GlobalTheory.LKMid
variable {H : Type} [Group H] (θ : H →* H)

theorem P2M_GlobalTheory_LKMid_TwCent_nrmG_succ__761adc64e376 (j : ℕ) (δ : H) : nrmG θ (j + 1) δ = nrmG θ j δ * (⇑θ)^[j] δ := by sorry

alias «GlobalTheory».«LKMid».«TwCent».«nrmG_succ'» := P2M_GlobalTheory_LKMid_TwCent_nrmG_succ__761adc64e376
