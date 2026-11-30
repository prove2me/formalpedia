-- Prove2me | Theorems.hex_89.hex_ba.Thm_Formalism_MainNotions_UnusedSlot80_BCW_prj_bT
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.prj_bT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:05:20.799605+00:00
-- url     : https://prove2.me/theorems/89baaca7-7b63-4011-9b17-1c8d3e558ee6
-- title:
--   BCW: prj b T
-- statement:
--   The BCW construction uses the prj b T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L185-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L185-L198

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
variable {LL LL' O O' : Type} [Field LL] [Field LL'] [Algebra LL LL'] [CommRing O] [Algebra O LL]
  [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL'] [IsScalarTower O O' LL']
  [IsScalarTower O LL LL'] {ι : Type} [Fintype ι]

theorem Formalism.MainNotions.UnusedSlot80.BCW.prj_bT (bO : Module.Basis ι O O') (bL : Module.Basis ι LL LL')
    (hb : ∀ i, bL i = algebraMap O' LL' (bO i)) (k : ι) {V : Type} [AddCommGroup V] [Module LL V]
    [Module O V] [IsScalarTower O LL V] (T : Submodule O V) (x : LL' ⊗[LL] V)
    (hx : x ∈ bT (LL' := LL') (O' := O') T) : prj (bL.coord k) V x ∈ T := by sorry
