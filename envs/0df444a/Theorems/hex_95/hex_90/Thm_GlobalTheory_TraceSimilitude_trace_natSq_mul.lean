-- Prove2me | Theorems.hex_95.hex_90.Thm_GlobalTheory_TraceSimilitude_trace_natSq_mul
-- name    : GlobalTheory.TraceSimilitude.trace_natSq_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:44:53.048307+00:00
-- url     : https://prove2.me/theorems/959027c5-1819-5cc2-8671-ffa8ba374fe9
-- title:
--   Trace Similitude: trace nat Sq mul
-- statement:
--   The Trace Similitude construction uses the trace nat Sq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalIsometryOfTraceSimilitudeSq.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalIsometryOfTraceSimilitudeSq.lean#L12-L15

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_cb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelBlockOfEq
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRationalIsometryOfTraceIsometry
import Definitions.hex_84.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalIsometryOfTraceSimilitudeSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
open GlobalTheory GlobalTheory.TraceSimilitude

theorem GlobalTheory.TraceSimilitude.trace_natSq_mul {E : Type} [Field E] [NumberField E] (N : ℕ) (x : E) :
    Algebra.trace ℚ E ((N : E) ^ 2 * x) = (N : ℚ) ^ 2 * Algebra.trace ℚ E x := by sorry
