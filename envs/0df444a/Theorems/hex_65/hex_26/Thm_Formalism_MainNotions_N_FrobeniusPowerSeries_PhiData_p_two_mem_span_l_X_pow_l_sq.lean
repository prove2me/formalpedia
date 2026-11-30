-- Prove2me | Theorems.hex_65.hex_26.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p_two_mem_span_l_X_pow_l_sq
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p_two_mem_span_l_X_pow_l_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:34:27.027223+00:00
-- url     : https://prove2.me/theorems/65261691-e513-4891-9d4f-41665a858dbe
-- title:
--   Phi Data: p two mem span l X pow l sq
-- statement:
--   The Phi Data construction uses the p two mem span l X pow l sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L108-L114

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p_two_mem_span_l_X_pow_l_sq : P.p 2 ∈ Ideal.span {C (l : O), (X : O⟦X⟧) ^ (l ^ 2)} := by sorry
