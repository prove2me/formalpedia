-- Prove2me | Theorems.hex_a1.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Tw_isRelevant_twist
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.isRelevant_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:17:45.823035+00:00
-- url     : https://prove2.me/theorems/a1372830-6d8d-41c6-8e7e-6b0d7231345e
-- title:
--   Tw: is Relevant twist
-- statement:
--   The Tw construction uses the is Relevant twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L273-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L273-L284

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Tw.isRelevant_twist (p : ℕ) {W : Ideal (MRing ι)} (hW : W ≠ ⊤) (hr : IsRelevant W) :
    IsRelevant (twist p W) := by sorry
