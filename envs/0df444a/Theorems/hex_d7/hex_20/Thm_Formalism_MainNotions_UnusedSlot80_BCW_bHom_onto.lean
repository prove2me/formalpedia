-- Prove2me | Theorems.hex_d7.hex_20.Thm_Formalism_MainNotions_UnusedSlot80_BCW_bHom_onto
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.bHom_onto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:00:12.871653+00:00
-- url     : https://prove2.me/theorems/d7209bbe-ab57-53e4-9e57-f50f47b93902
-- title:
--   BCW: b Hom onto
-- statement:
--   The BCW construction uses the b Hom onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangeMapMemLattice.lean#L332-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangeMapMemLattice.lean#L332-L334

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL LL' O O' : Type} [Field Qp] [Field LL]
  [Field LL'] [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
  [TopologicalSpace LL] [TopologicalSpace LL'] [IsTopologicalRing LL'] [CommRing O] [IsDomain O]
  [Algebra O LL] [IsFractionRing O LL] [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL']
  [IsScalarTower O O' LL'] [IsScalarTower O LL LL']

theorem Formalism.MainNotions.UnusedSlot80.BCW.bHom_onto (hc : Continuous (algebraMap LL LL')) (hO' : Function.Injective (algebraMap O' LL'))
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (hF : F.Onto) : (bHom (O' := O') hc hO' F).Onto := by sorry
