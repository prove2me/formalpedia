-- Prove2me | Theorems.hex_a3.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_span_rat_eq_top
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.span_rat_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:23.522876+00:00
-- url     : https://prove2.me/theorems/a34d627a-4dad-51ba-a63f-4cc29023235f
-- title:
--   Trace Integrality: span rat eq top
-- statement:
--   The Trace Integrality construction uses the span rat eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L25-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L25-L58

import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.span_rat_eq_top (S : HSpace E) (L : Submodule (𝓞 E) S.V) [hL : Submodule.IsLattice E L] :
    letI := qModule S; Submodule.span ℚ (L : Set S.V) = ⊤ := by sorry
