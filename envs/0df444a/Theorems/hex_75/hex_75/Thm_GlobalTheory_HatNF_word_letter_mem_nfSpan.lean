-- Prove2me | Theorems.hex_75.hex_75.Thm_GlobalTheory_HatNF_word_letter_mem_nfSpan
-- name    : GlobalTheory.HatNF.word_letter_mem_nfSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:24:53.911479+00:00
-- url     : https://prove2.me/theorems/75758aa9-7a2a-5fd6-97f8-a3bdce32ed4a
-- title:
--   Hat NF: word letter mem nf Span
-- statement:
--   The Hat NF construction uses the word letter mem nf Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordOperatorColumnMemNormalFormProductSpan.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordOperatorColumnMemNormalFormProductSpan.lean#L22-L23

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LetterColMemNormalFormProductSpanStatement
import Definitions.hex_5a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormProductSpanLeftMulClosedStatement
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorColumnMemNormalFormProductSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
omit [StarModule ℂ A]

theorem GlobalTheory.HatNF.word_letter_mem_nfSpan (d : Q.NFData P A) (T : Set A) {X : A} (hX : X ∈ T) : X ∈ nfSpan d T 0 0 1 := by sorry
