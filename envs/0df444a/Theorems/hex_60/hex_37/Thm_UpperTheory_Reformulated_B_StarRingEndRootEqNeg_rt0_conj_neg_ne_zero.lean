-- Prove2me | Theorems.hex_60.hex_37.Thm_UpperTheory_Reformulated_B_StarRingEndRootEqNeg_rt0_conj_neg_ne_zero
-- name    : UpperTheory.Reformulated.B.StarRingEndRootEqNeg.rt0_conj_neg_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:52.328936+00:00
-- url     : https://prove2.me/theorems/6037cbdd-b16b-42bc-8244-788b21d3ea08
-- title:
--   Star Ring End Root Eq Neg: rt0 conj neg ne zero
-- statement:
--   The Star Ring End Root Eq Neg construction uses the rt0 conj neg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateRootZeroThird.lean#L4-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateRootZeroThird.lean#L4-L22

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_13.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateRootZeroThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.StarRingEndRootEqNeg.rt0_conj_neg_ne_zero :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E]
      (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E), (starRingEnd ℂ : ℂ → ℂ) H.rt0 = -H.rt0 := by sorry
