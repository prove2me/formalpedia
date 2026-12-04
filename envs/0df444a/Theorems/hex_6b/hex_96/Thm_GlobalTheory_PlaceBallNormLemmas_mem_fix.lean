-- Prove2me | Theorems.hex_6b.hex_96.Thm_GlobalTheory_PlaceBallNormLemmas_mem_fix
-- name    : GlobalTheory.PlaceBallNormLemmas.mem_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:17:39.754191+00:00
-- url     : https://prove2.me/theorems/6b96d522-5e36-5cc4-b973-596b64397a24
-- title:
--   Place Ball Norm Lemmas: mem fix
-- statement:
--   The Place Ball Norm Lemmas construction uses the mem fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L162-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L162-L171

import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Theorems.hex_4a.hex_56.Thm_GlobalTheory_CNorm_mem_fix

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
omit [NumberField E]

theorem GlobalTheory.PlaceBallNormLemmas.mem_fix (τ : E →+* PadicAlgCl l) (σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) :
    σ ∈ (compl τ).fixingSubgroup ↔ ∀ x, σ (τ x) = τ x := by sorry
