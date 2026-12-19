-- Prove2me | Theorems.hex_d6.hex_2c.Thm_GlobalTheory_PadicNormCastBounds_norm_natCast_of_coprime
-- name    : GlobalTheory.PadicNormCastBounds.norm_natCast_of_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:25:03.01879+00:00
-- url     : https://prove2.me/theorems/d62cf32f-83ec-58fd-97e4-2ebe792162d4
-- title:
--   Padic Norm Cast Bounds: norm nat Cast of coprime
-- statement:
--   The Padic Norm Cast Bounds construction uses the norm nat Cast of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastOfCoprime.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastOfCoprime.lean#L26-L28

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_7f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastOfCoprime
import Theorems.hex_ff.hex_5a.Thm_Formalism_MainNotions_ExistsIdealDenominator_norm_natCast_of_coprime
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicNormCastBounds
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.PadicNormCastBounds.norm_natCast_of_coprime {a : ℕ} (ha : a.Coprime l) : ‖(a : PadicAlgCl l)‖ = 1 := by sorry
