-- Prove2me | Theorems.hex_57.hex_10.Thm_GlobalTheory_OrbitAnalytic_analyticAt_of_bound
-- name    : GlobalTheory.OrbitAnalytic.analyticAt_of_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:33:25.270876+00:00
-- url     : https://prove2.me/theorems/5710c364-c368-4644-97e8-0bc8647d284f
-- title:
--   Orbit Analytic: analytic At of bound
-- statement:
--   The Orbit Analytic construction uses the analytic At of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AnalyticOnNhdOrbitOfDerivSeqNormEq.lean#L130-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AnalyticOnNhdOrbitOfDerivSeqNormEq.lean#L130-L192

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open Filter Topology
open GlobalTheory GlobalTheory.OrbitAnalytic

theorem GlobalTheory.OrbitAnalytic.analyticAt_of_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → ℝ → E) (hf : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t) (C r : ℝ) (hr : 0 < r)
    (hM : ∀ k t, ‖f k t‖ ≤ C * (k.factorial : ℝ) / r ^ k) (a : ℝ) :
    AnalyticAt ℝ (f 0) a := by sorry
