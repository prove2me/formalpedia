-- Prove2me | Theorems.hex_a2.hex_f6.Thm_UpperTheory_Reformulated_B_IntegralClosureCriterionSecond_okc_of
-- name    : UpperTheory.Reformulated.B.IntegralClosureCriterionSecond.okc_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:51:40.692472+00:00
-- url     : https://prove2.me/theorems/a2f636f0-8889-5fe6-b3d2-afc2ac6685d8
-- title:
--   Integral Closure Criterion Second: okc of
-- statement:
--   The Integral Closure Criterion Second construction uses the okc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralClosureCriterionSecond.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralClosureCriterionSecond.lean#L21-L32

import Mathlib
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_18.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralImagQuadraticHalfInt
import Definitions.hex_df.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralClosureCriterionSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IntegralClosureCriterionSecond.okc_of :
    ∀ (D : Formalism.BasicNotions.D7) (u : NumberField.RingOfIntegers ↥D.host.K),
      UpperTheory.Reformulated.B.IntegralClosureCriterionSecond.OKc D ((D.host.φ₀ : D.host.E → ℂ) (↑(↑u : ↥D.host.K) : D.host.E)) := by sorry
