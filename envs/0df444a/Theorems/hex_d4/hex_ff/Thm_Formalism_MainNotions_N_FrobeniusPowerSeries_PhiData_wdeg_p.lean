-- Prove2me | Theorems.hex_d4.hex_ff.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_wdeg_p
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.wdeg_p
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:33:41.747154+00:00
-- url     : https://prove2.me/theorems/d4ffb0fb-10a4-4116-b573-6370a26cd4fe
-- title:
--   Phi Data: wdeg p
-- statement:
--   The Phi Data construction uses the wdeg p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L96-L98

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.wdeg_p (s : ℕ) : wdeg (P.p s) = l ^ s := by sorry
