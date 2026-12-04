-- Prove2me | Theorems.hex_b0.hex_02.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_shortSpan_of_pos
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortSpan_of_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:26:31.126566+00:00
-- url     : https://prove2.me/theorems/b0027801-2b25-571a-a883-737bf303a737
-- title:
--   Trace Integrality: short Span of pos
-- statement:
--   The Trace Integrality construction uses the short Span of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L22-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L22-L73

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortSpan_of_pos (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK)
    (hpos : S.IsPosDef) (q : ℕ) (hq : q ≠ 0) :
    ShortSpan S q (18 * (S.rank : ℝ) ^ 2 *
      ((q : ℝ) * ((discr E).natAbs : ℝ) ^ 2) ^ (1 / (finrank ℚ E : ℝ)) + 18) := by sorry
