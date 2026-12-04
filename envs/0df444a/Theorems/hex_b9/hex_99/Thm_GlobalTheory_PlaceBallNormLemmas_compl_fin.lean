-- Prove2me | Theorems.hex_b9.hex_99.Thm_GlobalTheory_PlaceBallNormLemmas_compl_fin
-- name    : GlobalTheory.PlaceBallNormLemmas.compl_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:17:16.254089+00:00
-- url     : https://prove2.me/theorems/b999b6d0-a57e-5290-81c6-10691c2ebaac
-- title:
--   Place Ball Norm Lemmas: compl fin
-- statement:
--   The Place Ball Norm Lemmas construction uses the compl fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L146-L149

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
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem GlobalTheory.PlaceBallNormLemmas.compl_fin (τ : E →+* PadicAlgCl l) : FiniteDimensional ℚ_[l] (compl τ) := by sorry
