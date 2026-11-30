-- Prove2me | Theorems.hex_9b.hex_e2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_V2
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.V2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:30.505005+00:00
-- url     : https://prove2.me/theorems/9be261f4-0393-488a-8661-84a071a64547
-- title:
--   Frobenius Power Series: V2
-- statement:
--   The Frobenius Power Series construction uses the V2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L357-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L357-L367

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.V2 {g : O⟦X⟧} (hg : IsDist g) (k B' s : ℕ) (hk : k ≤ B') (F : O⟦X⟧)
    (h : g ^ k * F ∈ Ideal.span {C ϖ ^ s, g ^ B'}) : F ∈ Ideal.span {C ϖ ^ s, g ^ (B' - k)} := by sorry
