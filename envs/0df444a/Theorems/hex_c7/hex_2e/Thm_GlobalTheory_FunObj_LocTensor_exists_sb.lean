-- Prove2me | Theorems.hex_c7.hex_2e.Thm_GlobalTheory_FunObj_LocTensor_exists_sb
-- name    : GlobalTheory.FunObj.LocTensor.exists_sb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:02:59.093483+00:00
-- url     : https://prove2.me/theorems/c72ed49a-7f42-529c-9ce3-32380c3a7627
-- title:
--   Loc Tensor: exists sb
-- statement:
--   The Loc Tensor construction uses the exists sb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L131-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L131-L149

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel GlobalTheory.PlaceModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem GlobalTheory.FunObj.LocTensor.exists_sb (hS : ΛS.FG) (hT : ΛT.FG) {e : AE D} (he : e * e = e) {Y : Type} (F : WO S T → Y → ℂ) {k : ℕ} (hk : 0 < k)
    (h1 : ∀ u ∈ latO S T ΛS ΛT fun _ => True, ∀ t y, F (t + k • u) y = F t y)
    (h2 : ∀ t y, IsHalf e t → F t y ≠ 0 → k • t ∈ latO S T ΛS ΛT fun _ => True) :
    ∃ (ι : Type) (s : Finset ι) (a : ι → WO S T → ℂ) (r : ι → WO S T),
      (∀ i ∈ s, IsSBHalf e (latO S T ΛS ΛT fun _ => True) (a i)) ∧ ∀ t y, IsHalf e t → F t y = ∑ i ∈ s, a i t * F (r i) y := by sorry
