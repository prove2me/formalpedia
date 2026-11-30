-- Prove2me | Theorems.hex_74.hex_94.Thm_Formalism_MainNotions_UnusedSlot80_BCW_coord_basis
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.coord_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:50:34.096127+00:00
-- url     : https://prove2.me/theorems/7494c953-b380-5728-a6c5-88d9f91aa97b
-- title:
--   BCW: coord basis
-- statement:
--   The BCW construction uses the coord basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L181-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L181-L183

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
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
variable {LL LL' O O' : Type} [Field LL] [Field LL'] [Algebra LL LL'] [CommRing O] [Algebra O LL]
  [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL'] [IsScalarTower O O' LL']
  [IsScalarTower O LL LL'] {ι : Type} [Fintype ι]

theorem Formalism.MainNotions.UnusedSlot80.BCW.coord_basis (bL : Module.Basis ι LL LL') (i k : ι) :
    bL.coord k (bL i) = if i = k then 1 else 0 := by sorry
