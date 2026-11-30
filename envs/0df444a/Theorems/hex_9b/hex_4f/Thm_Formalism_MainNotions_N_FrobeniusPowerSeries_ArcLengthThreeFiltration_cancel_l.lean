-- Prove2me | Theorems.hex_9b.hex_4f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_cancel_l
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.cancel_l
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:52:43.278593+00:00
-- url     : https://prove2.me/theorems/9b4fcc1b-6899-492f-bc74-eb3785683fbb
-- title:
--   Arc Length Three Filtration: cancel l
-- statement:
--   The Arc Length Three Filtration construction uses the cancel l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/MemPairXIff.lean#L62-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/MemPairXIff.lean#L62-L80

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
import Definitions.hex_c8.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairXIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.cancel_l {l : ℕ} [Fact l.Prime] {ϖ : O} (hϖ : Irreducible ϖ) (hl0 : (l : O) ≠ 0) (k s B : ℕ)
    (hks : k ≤ s) (f : O⟦X⟧)
    (h : C (l : O) ^ k * f ∈ Ideal.span {C ϖ ^ (eO (O := O) l * s), (X : O⟦X⟧) ^ B}) :
    f ∈ Ideal.span {C ϖ ^ (eO (O := O) l * (s - k)), (X : O⟦X⟧) ^ B} := by sorry
