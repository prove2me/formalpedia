-- Prove2me | Theorems.hex_b5.hex_7a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p_one_pow_mem_span_X_pow_mul_l_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p_one_pow_mem_span_X_pow_mul_l_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:02.277331+00:00
-- url     : https://prove2.me/theorems/b57a2589-5965-4a45-b3ef-30282ae6182f
-- title:
--   Phi Data: p one pow mem span X pow mul l pow
-- statement:
--   The Phi Data construction uses the p one pow mem span X pow mul l pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L337-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L337-L355

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p_one_pow_mem_span_X_pow_mul_l_pow (A' s : ℕ) (hs : 1 ≤ s) :
    P.p 1 ^ (A' + s - 1) ∈ Ideal.span {(X : O⟦X⟧) ^ (l * A'), C (l : O) ^ s} := by sorry
