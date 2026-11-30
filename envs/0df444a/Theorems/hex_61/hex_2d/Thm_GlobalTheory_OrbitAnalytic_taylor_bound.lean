-- Prove2me | Theorems.hex_61.hex_2d.Thm_GlobalTheory_OrbitAnalytic_taylor_bound
-- name    : GlobalTheory.OrbitAnalytic.taylor_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:17.937784+00:00
-- url     : https://prove2.me/theorems/612d302d-feb8-52b9-a3e8-a2fcf7b1872c
-- title:
--   Orbit Analytic: taylor bound
-- statement:
--   The Orbit Analytic construction uses the taylor bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AnalyticOnNhdOrbitOfDerivSeqNormEq.lean#L82-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AnalyticOnNhdOrbitOfDerivSeqNormEq.lean#L82-L128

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

theorem GlobalTheory.OrbitAnalytic.taylor_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ → E) (hf : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t) (a z : ℝ) (N : ℕ) (M : ℝ)
    (hM : ∀ t, ‖f (N + 1) t‖ ≤ M) :
    ‖f 0 (a + z) - ∑ k ∈ Finset.range (N + 1), (z ^ k / (k.factorial : ℝ)) • f k a‖
      ≤ |z| ^ (N + 1) / (N.factorial : ℝ) * M := by sorry
