-- Prove2me | Theorems.hex_7b.hex_f4.Thm_GlobalTheory_PlaceBallNormLemmas_norm_aut
-- name    : GlobalTheory.PlaceBallNormLemmas.norm_aut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:16:36.173516+00:00
-- url     : https://prove2.me/theorems/7bf4eab0-14d4-54bb-9583-d9976624f59b
-- title:
--   Place Ball Norm Lemmas: norm aut
-- statement:
--   The Place Ball Norm Lemmas construction uses the norm aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L40-L41

import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PlaceBallNormLemmas
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PlaceBallNormLemmas.norm_aut (σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (x : PadicAlgCl l) : ‖σ x‖ = ‖x‖ := by sorry
