-- Prove2me | Theorems.hex_5a.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_descent
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.descent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:07.264802+00:00
-- url     : https://prove2.me/theorems/5a567ad1-cb43-4595-8546-fd530c1501a3
-- title:
--   Cont D: descent
-- statement:
--   The Cont D construction uses the descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L70-L82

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.descent {ϖ : O} (hϖ : Irreducible ϖ) (S : O⟦X⟧ → Prop)
    (h0 : ∀ F, S F → F.map (IsLocalRing.residue O) = 0)
    (h1 : ∀ F, S (C ϖ * F) → S F) (F : O⟦X⟧) (hF : S F) : F = 0 := by sorry
