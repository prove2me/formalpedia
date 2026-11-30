-- Prove2me | Theorems.hex_86.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Tw_twist_isPrime
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.twist_isPrime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:49.052087+00:00
-- url     : https://prove2.me/theorems/86cd2278-2d84-4e52-9973-c8f43782aa34
-- title:
--   Tw: twist is Prime
-- statement:
--   The Tw construction uses the twist is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsPrime.lean#L56-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsPrime.lean#L56-L211

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_5b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw

theorem GlobalTheory.CompanionTheory.Ar.Tw.twist_isPrime (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (p : ℕ)
    (W : Ideal (MRing ι)) (hW : W.IsPrime) (hN : NoRoot p W) : (twist p W).IsPrime := by sorry
