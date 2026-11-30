-- Prove2me | Theorems.hex_6d.hex_61.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_eq_of_X
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_eq_of_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:41.477076+00:00
-- url     : https://prove2.me/theorems/6d6165f6-1b66-5660-9137-c67974549df6
-- title:
--   Phi Data: Cont D eq of X
-- statement:
--   The Phi Data construction uses the Cont D eq of X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L236-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L236-L259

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_eq_of_X (h : O⟦X⟧ →ₐ[O] O⟦X⟧) (hX : h X = P.φ X) (f : O⟦X⟧) :
    h f = P.φ f := by sorry
