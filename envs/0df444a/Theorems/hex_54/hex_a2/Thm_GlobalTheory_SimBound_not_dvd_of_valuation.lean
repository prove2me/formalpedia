-- Prove2me | Theorems.hex_54.hex_a2.Thm_GlobalTheory_SimBound_not_dvd_of_valuation
-- name    : GlobalTheory.SimBound.not_dvd_of_valuation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:10:57.665612+00:00
-- url     : https://prove2.me/theorems/54a255e1-d22f-5565-9963-d463139284a3
-- title:
--   Sim Bound: not dvd of valuation
-- statement:
--   The Sim Bound construction uses the not dvd of valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeFactorFormGroupBoundedOfTestSupport.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeFactorFormGroupBoundedOfTestSupport.lean#L43-L51

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_af.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.SimBound

theorem GlobalTheory.SimBound.not_dvd_of_valuation {q : ℕ} (hq : q.Prime) (v : HeightOneSpectrum ℤ)
    (hv : v.asIdeal = Ideal.span {(q : ℤ)}) {r : ℚ} (hr : v.valuation ℚ r = 1) :
    ¬ (q : ℤ) ∣ r.num ∧ ¬ (q : ℤ) ∣ (r.den : ℤ) := by sorry
