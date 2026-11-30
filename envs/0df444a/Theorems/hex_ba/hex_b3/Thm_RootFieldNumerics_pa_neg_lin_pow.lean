-- Prove2me | Theorems.hex_ba.hex_b3.Thm_RootFieldNumerics_pa_neg_lin_pow
-- name    : RootFieldNumerics.pa_neg_lin_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:17.961033+00:00
-- url     : https://prove2.me/theorems/bab350ac-2a71-4f00-9ab2-0a8d25c0993e
-- title:
--   Root Field Numerics: pa neg lin pow
-- statement:
--   The Root Field Numerics construction uses the pa neg lin pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PolarizationCoefficientsBound.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PolarizationCoefficientsBound.lean#L7-L33

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_04.hex_21.Def_Development_WeilBound_CoreStatements_FlagImmersions_PolarizationCoefficientsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics

theorem RootFieldNumerics.pa_neg_lin_pow {J : Type} [Fintype J] [DecidableEq J] (d : ℕ) (c : J → ℝ) :
    ((-∑ x, C (c x) * X x : MvPolynomial J ℝ)) ^ d =
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset J) d,
        ((-1) ^ d * (m.multinomial : ℝ) * m.prod (fun r e => c r ^ e)) • monomial m (1 : ℝ) := by sorry
