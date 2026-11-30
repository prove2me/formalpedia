-- Prove2me | Theorems.hex_8d.hex_88.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_level_poly_decomposition
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.level_poly_decomposition
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:55:36.904274+00:00
-- url     : https://prove2.me/theorems/8d88b69f-5ebb-4545-b2cd-b75f148f89ad
-- title:
--   Frobenius Power Series: level poly decomposition
-- statement:
--   The Frobenius Power Series construction uses the level poly decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsUnitOfResidueConstNeZero.lean#L62-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsUnitOfResidueConstNeZero.lean#L62-L115

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_b9.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsUnitOfResidueConstNeZero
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.level_poly_decomposition (P : PhiData O l) (s : ℕ) (hs : 1 ≤ s) :
    ∃ e h : O⟦X⟧, P.p s = C (l : O) * e + X ^ l * h ∧ residueConst e ≠ 0 := by sorry
