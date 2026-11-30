-- Prove2me | Theorems.hex_77.hex_d8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_lineCoeffQuadratic_mem
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.lineCoeffQuadratic_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:39:27.639163+00:00
-- url     : https://prove2.me/theorems/77d84709-edd5-4dd4-ad7b-6e4f2a76f618
-- title:
--   Phi Data: line Coeff Quadratic mem
-- statement:
--   The Phi Data construction uses the line Coeff Quadratic mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L227-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L227-L229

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.lineCoeffQuadratic_mem (B y : ℕ) (hB : 1 ≤ B) (hy : 1 ≤ y) :
    P.p 1 ^ y ∈ Ideal.span {C (l : O) ^ (y + 1 - (B + l - 1) / l), (X : O⟦X⟧) ^ B} := by sorry
