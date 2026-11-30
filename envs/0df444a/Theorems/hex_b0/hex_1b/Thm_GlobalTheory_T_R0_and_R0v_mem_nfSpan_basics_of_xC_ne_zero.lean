-- Prove2me | Theorems.hex_b0.hex_1b.Thm_GlobalTheory_T_R0_and_R0v_mem_nfSpan_basics_of_xC_ne_zero
-- name    : GlobalTheory.T.R0_and_R0v_mem_nfSpan_basics_of_xC_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:23:38.713821+00:00
-- url     : https://prove2.me/theorems/b01b3cae-64ac-4371-a957-7f3e97d4850d
-- title:
--   T: R0 and R0v mem nf Span basics of x C ne zero
-- statement:
--   The T construction uses the R0 and R0v mem nf Span basics of x C ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/R0MemNfSpanOfHatHypStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/R0MemNfSpanOfHatHypStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHyp
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_20.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHypStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.R0_and_R0v_mem_nfSpan_basics_of_xC_ne_zero : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ y : ℝ, (∀ ρ : M.Ty P, M.xC P ρ (y : ℂ) ≠ 0 ∧ M.xC P ρ ((y : ℂ) - 1) ≠ 0 ∧ M.xC P ρ ((y : ℂ) + 1) ≠ 0) → d.L.R0 y ∈ nfSpan d (basics d) 0 0 1 ∧ d.L.R0v y ∈ nfSpan d (basics d) 0 0 1 := by sorry
