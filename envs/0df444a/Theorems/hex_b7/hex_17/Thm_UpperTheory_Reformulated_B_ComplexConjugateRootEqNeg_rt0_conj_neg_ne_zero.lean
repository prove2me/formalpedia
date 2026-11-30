-- Prove2me | Theorems.hex_b7.hex_17.Thm_UpperTheory_Reformulated_B_ComplexConjugateRootEqNeg_rt0_conj_neg_ne_zero
-- name    : UpperTheory.Reformulated.B.ComplexConjugateRootEqNeg.rt0_conj_neg_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:10.633582+00:00
-- url     : https://prove2.me/theorems/b717bcce-8f28-5b0e-bdc2-1b187d8fd7eb
-- title:
--   Complex Conjugate Root Eq Neg: rt0 conj neg ne zero
-- statement:
--   The Complex Conjugate Root Eq Neg construction uses the rt0 conj neg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateRootZero.lean#L4-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateRootZero.lean#L4-L23

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_ed.hex_1a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateRootZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ComplexConjugateRootEqNeg.rt0_conj_neg_ne_zero :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E]
      (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E), (starRingEnd ℂ : ℂ → ℂ) H.rt0 = -H.rt0 := by sorry
