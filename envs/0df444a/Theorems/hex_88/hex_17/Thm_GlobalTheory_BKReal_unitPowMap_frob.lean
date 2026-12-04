-- Prove2me | Theorems.hex_88.hex_17.Thm_GlobalTheory_BKReal_unitPowMap_frob
-- name    : GlobalTheory.BKReal.unitPowMap_frob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:53.538317+00:00
-- url     : https://prove2.me/theorems/8817f8db-3d82-55b6-84a1-2ae6695ed9fc
-- title:
--   BKReal: unit Pow Map frob
-- statement:
--   The BKReal construction uses the unit Pow Map frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/RealisesUnitPow.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/RealisesUnitPow.lean#L106-L113

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.Prism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.BKReal.unitPowMap_frob (F : FinExt l) {T J : Type} [AddCommGroup T] [Module ℤ_[l] T] [Fintype J]
    [DecidableEq J] (β : Module.Basis J ℤ_[l] T) (d : Ainf l) (hd : d ≠ 0) (x m : J → Ainf l) (k : ℕ)
    (h : IsFrac d (LocalizedModule.mk (piMap WittVector.frobenius J x) 1) m k) :
    inclW l d ^ k • TensorProduct.map (frobW l).toLinearMap LinearMap.id (unitPowMap F β x) =
      unitPowMap F β m := by sorry
