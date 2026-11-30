-- Prove2me | Theorems.hex_62.hex_87.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_residueConst_X_eq_zero
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.residueConst_X_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:19:34.423503+00:00
-- url     : https://prove2.me/theorems/6287981d-7238-47f2-9b3b-4fc94cb160d3
-- title:
--   Frobenius Power Series: residue Const X eq zero
-- statement:
--   The Frobenius Power Series construction uses the residue Const X eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsUnitOfResidueConstNeZero.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsUnitOfResidueConstNeZero.lean#L20-L22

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.residueConst_X_eq_zero : residueConst (X : O⟦X⟧) = 0 := by sorry
