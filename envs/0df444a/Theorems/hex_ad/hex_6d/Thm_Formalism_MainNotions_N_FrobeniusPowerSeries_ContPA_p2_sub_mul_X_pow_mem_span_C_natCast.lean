-- Prove2me | Theorems.hex_ad.hex_6d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_p2_sub_mul_X_pow_mem_span_C_natCast
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p2_sub_mul_X_pow_mem_span_C_natCast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:07:31.738454+00:00
-- url     : https://prove2.me/theorems/ad6d6ea0-7c61-4ef7-b958-7734f8e082f0
-- title:
--   Cont PA: p2 sub mul X pow mem span C nat Cast
-- statement:
--   The Cont PA construction uses the p2 sub mul X pow mem span C nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/P2PowMemSpanCUniformizerPowP1PowMulXPow.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/P2PowMemSpanCUniformizerPowP1PowMulXPow.lean#L33-L44

import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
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
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [hlp : Fact l.Prime] {p1 p2 e u α β : O⟦X⟧}

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p2_sub_mul_X_pow_mem_span_C_natCast (hp : p1 = C (l : O) * e + u * X ^ l) (hp2 : p2 = C (l : O) * α + β * p1 ^ l) :
    p2 - β * (u ^ l * X ^ (l * l)) ∈ Ideal.span {(C (l : O) : O⟦X⟧)} := by sorry
