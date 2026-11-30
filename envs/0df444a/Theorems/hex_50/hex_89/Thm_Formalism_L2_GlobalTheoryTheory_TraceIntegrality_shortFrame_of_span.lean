-- Prove2me | Theorems.hex_50.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_shortFrame_of_span
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortFrame_of_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:30:06.678918+00:00
-- url     : https://prove2.me/theorems/5089c7ad-0d40-5f07-9aea-e906ee936c18
-- title:
--   Trace Integrality: short Frame of span
-- statement:
--   The Trace Integrality construction uses the short Frame of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortSpan.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortSpan.lean#L19-L30

import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortFrame_of_span (S : HSpace E) (q : ℕ) (ρ : ℝ) (h : ShortSpan S q ρ) : ShortFrame S q ρ := by sorry
