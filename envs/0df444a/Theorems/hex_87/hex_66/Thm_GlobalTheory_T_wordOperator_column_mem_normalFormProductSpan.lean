-- Prove2me | Theorems.hex_87.hex_66.Thm_GlobalTheory_T_wordOperator_column_mem_normalFormProductSpan
-- name    : GlobalTheory.T.wordOperator_column_mem_normalFormProductSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:38:54.57272+00:00
-- url     : https://prove2.me/theorems/8766281c-9c16-52db-8602-13279fa916be
-- title:
--   T: word Operator column mem normal Form Product Span
-- statement:
--   The T construction uses the word Operator column mem normal Form Product Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordOperatorColumnMemNormalFormProductSpanStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordOperatorColumnMemNormalFormProductSpanStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorColumnMemNormalFormProductSpan
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_1d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorColumnMemNormalFormProductSpanStatement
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

theorem GlobalTheory.T.wordOperator_column_mem_normalFormProductSpan : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ (L : LevelData A P.r) (st : Start A) (s : ℂ), Comparison₂ d L st s → ∀ (S : Type) [Fintype S] [DecidableEq S], ∀ w : List (Letter ℂ S), admitted st w → ∀ e : Ix S, ((ofWord L st w).F * TL.bTA L w) e e1 ∈ nfSpan d (hats d.L) w.length 0 w.length := by sorry
