-- Prove2me | Theorems.hex_6f.hex_b0.Thm_GlobalTheory_T_ptsIntegral_conjLine_eq
-- name    : GlobalTheory.T.ptsIntegral_conjLine_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:49:03.118165+00:00
-- url     : https://prove2.me/theorems/6fb0142a-798f-4045-bde2-cae37f8307c9
-- title:
--   T: pts Integral conj Line eq
-- statement:
--   The T construction uses the pts Integral conj Line eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PtsIntegralConjLineEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PtsIntegralConjLineEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_31.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralConjLineEq
import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_7d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralConjLineEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ptsIntegral_conjLine_eq : PtsIndepStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Q : Ideal (MRing ι)) (e : ℕ) (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι), IsArithVar Q (e + 1) → (∀ j, IsSmoothHerm (L j)) → IsSmoothHerm A → IsSectionOn Q A s → ptsIntegral Q (pot fun j => conjLine (L j)) (logNorm (conjLine A) s) = ptsIntegral Q (pot L) (logNorm A s) := by sorry
