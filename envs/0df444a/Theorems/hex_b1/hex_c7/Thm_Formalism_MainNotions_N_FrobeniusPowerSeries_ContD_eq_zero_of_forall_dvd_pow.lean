-- Prove2me | Theorems.hex_b1.hex_c7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_eq_zero_of_forall_dvd_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.eq_zero_of_forall_dvd_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:53.32308+00:00
-- url     : https://prove2.me/theorems/b1c72c46-767f-49bb-9305-7b67153ee768
-- title:
--   Cont D: eq zero of forall dvd pow
-- statement:
--   The Cont D construction uses the eq zero of forall dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L112-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L112-L127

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.eq_zero_of_forall_dvd_pow {ϖ : O} (hϖ : Irreducible ϖ) {g : O⟦X⟧} (hg : ¬ C ϖ ∣ g)
    (hg0 : constantCoeff (g.map (IsLocalRing.residue O)) = 0) (F : O⟦X⟧)
    (hF : ∀ N : ℕ, g ^ N ∣ F) : F = 0 := by sorry
