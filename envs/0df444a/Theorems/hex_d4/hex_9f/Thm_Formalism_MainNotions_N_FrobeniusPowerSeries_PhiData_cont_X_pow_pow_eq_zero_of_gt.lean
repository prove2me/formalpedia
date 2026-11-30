-- Prove2me | Theorems.hex_d4.hex_9f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_cont_X_pow_pow_eq_zero_of_gt
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.cont_X_pow_pow_eq_zero_of_gt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:25.762885+00:00
-- url     : https://prove2.me/theorems/d49faaca-583e-4553-b2bb-2db47efa90c3
-- title:
--   Phi Data: cont X pow pow eq zero of gt
-- statement:
--   The Phi Data construction uses the cont X pow pow eq zero of gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L231-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L231-L233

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
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.cont_X_pow_pow_eq_zero_of_gt (B y : ℕ) (hB : 1 ≤ B) (hy : 1 ≤ y) (hlt : l * y < B) :
    cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y) = 0 := by sorry
