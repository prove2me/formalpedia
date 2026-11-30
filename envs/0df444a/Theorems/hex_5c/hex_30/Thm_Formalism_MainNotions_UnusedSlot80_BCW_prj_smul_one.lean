-- Prove2me | Theorems.hex_5c.hex_30.Thm_Formalism_MainNotions_UnusedSlot80_BCW_prj_smul_one
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.prj_smul_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:21.672188+00:00
-- url     : https://prove2.me/theorems/5c30f607-5426-5c5b-b1e0-e27cddef907e
-- title:
--   BCW: prj smul one
-- statement:
--   The BCW construction uses the prj smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L200-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L200-L205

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

theorem Formalism.MainNotions.UnusedSlot80.BCW.prj_smul_one (bO : Module.Basis ι O O') (bL : Module.Basis ι LL LL')
    (hb : ∀ i, bL i = algebraMap O' LL' (bO i)) {V : Type} [AddCommGroup V] [Module LL V]
    (i k : ι) (v : V) :
    prj (bL.coord k) V ((bO i) • ((1 : LL') ⊗ₜ[LL] v)) = if i = k then v else 0 := by sorry
