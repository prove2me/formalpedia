-- Prove2me | Theorems.hex_59.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_BCW_sum_eq
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.sum_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:00:38.879388+00:00
-- url     : https://prove2.me/theorems/594b9661-31a4-422f-8873-ac6fc13558cb
-- title:
--   BCW: sum eq
-- statement:
--   The BCW construction uses the sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L373-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L373-L382

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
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

theorem Formalism.MainNotions.UnusedSlot80.BCW.sum_eq {LL LL' O O' : Type} [Field LL] [Field LL'] [Algebra LL LL'] [CommRing O]
    [Algebra O LL] [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL']
    [IsScalarTower O O' LL'] [IsScalarTower O LL LL'] {ι : Type} [Fintype ι]
    (bO : Module.Basis ι O O') (bL : Module.Basis ι LL LL')
    (hb : ∀ i, bL i = algebraMap O' LL' (bO i)) {V : Type} [AddCommGroup V] [Module LL V]
    (c : ι → V) (k : ι) :
    prj (bL.coord k) V (∑ i, bO i • ((1 : LL') ⊗ₜ[LL] c i)) = c k := by sorry
