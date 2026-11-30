-- Prove2me | Theorems.hex_a2.hex_3c.Thm_GlobalTheory_LatTrace_isIntegral_trace_of_isIntegral
-- name    : GlobalTheory.LatTrace.isIntegral_trace_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:10.179656+00:00
-- url     : https://prove2.me/theorems/a23c4c5a-9245-4c2f-bd54-631dbc33cc3e
-- title:
--   Lat Trace: is Integral trace of is Integral
-- statement:
--   The Lat Trace construction uses the is Integral trace of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceIntegralOfPreservedLattice.lean#L51-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceIntegralOfPreservedLattice.lean#L51-L88

import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceIntegralOfPreservedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LatTrace
open Polynomial

theorem GlobalTheory.LatTrace.isIntegral_trace_of_isIntegral {K : Type} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : IsIntegral ℤ M) : IsIntegral ℤ M.trace := by sorry
