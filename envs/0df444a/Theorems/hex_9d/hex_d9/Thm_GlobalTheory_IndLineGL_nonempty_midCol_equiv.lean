-- Prove2me | Theorems.hex_9d.hex_d9.Thm_GlobalTheory_IndLineGL_nonempty_midCol_equiv
-- name    : GlobalTheory.IndLineGL.nonempty_midCol_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:10:28.087996+00:00
-- url     : https://prove2.me/theorems/9dd91ace-2cd8-586c-82f3-91dc0249e5e9
-- title:
--   Ind Line GL: nonempty mid Col equiv
-- statement:
--   The Ind Line GL construction uses the nonempty mid Col equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L156-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L156-L182

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_a0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquiv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {c : Fin 3 → ι → Type} [∀ j i, Fintype (c j i)] [∀ j i, DecidableEq (c j i)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable (g : ∀ j, (Σ i, c j i) ≃ Fin (blk3 m j)) (ρ : Representation ℂ (∀ j, Levi k (c j)) X)
variable {g ρ}

theorem GlobalTheory.IndLineGL.nonempty_midCol_equiv (hZ : {z : Levi k (fun j : Fin 3 => Fin (blk3 m j)) |
      ∀ w : X, midColSrc g ρ ⟨midColDrop k m z, midColDrop_mem g z⟩ w = w} ∈ nhds 1) :
    Nonempty (Representation.Equiv ((relInd g ρ).comp (midIncl k m))
      (parInd (g 1) (ρ.comp (MonoidHom.mulSingle (fun j => Levi k (c j)) 1)))) := by sorry
