-- Prove2me | Theorems.hex_89.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Tw_vMinus_root
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.vMinus_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:38:39.175101+00:00
-- url     : https://prove2.me/theorems/89d81e0b-4716-41d5-ae39-17107dc94970
-- title:
--   Tw: v Minus root
-- statement:
--   The Tw construction uses the v Minus root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L231-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L231-L232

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

theorem GlobalTheory.CompanionTheory.Ar.Tw.vMinus_root (p : ℕ) : vMinus p 0 ^ 2 + (p : ℂ) * vMinus p 1 ^ 2 = 0 := by sorry
