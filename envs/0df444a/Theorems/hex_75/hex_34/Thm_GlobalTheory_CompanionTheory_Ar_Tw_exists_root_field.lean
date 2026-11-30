-- Prove2me | Theorems.hex_75.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Tw_exists_root_field
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.exists_root_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:17:19.642035+00:00
-- url     : https://prove2.me/theorems/75343575-faf6-40df-95ef-6bc2ee32a91f
-- title:
--   Tw: exists root field
-- statement:
--   The Tw construction uses the exists root field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsPrime.lean#L7-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsPrime.lean#L7-L54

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

theorem GlobalTheory.CompanionTheory.Ar.Tw.exists_root_field {D : Type} [CommRing D] [IsDomain D] (p : ℕ)
    (h : ∀ a b : D, a ^ 2 + (p : D) * b ^ 2 = 0 → b = 0) :
    ∃ (E : Type) (_ : Field E) (i : D →+* E) (s : E), s ^ 2 = -(p : E) ∧
      ∀ u v : D, i u + i v * s = 0 → u = 0 ∧ v = 0 := by sorry
