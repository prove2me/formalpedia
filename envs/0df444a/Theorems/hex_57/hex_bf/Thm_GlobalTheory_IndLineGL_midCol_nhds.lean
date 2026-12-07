-- Prove2me | Theorems.hex_57.hex_bf.Thm_GlobalTheory_IndLineGL_midCol_nhds
-- name    : GlobalTheory.IndLineGL.midCol_nhds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:10:49.966483+00:00
-- url     : https://prove2.me/theorems/57bfbe70-b15e-5de3-8bb1-2e8a0a7c798c
-- title:
--   Ind Line GL: mid Col nhds
-- statement:
--   The Ind Line GL construction uses the mid Col nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L188-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L188-L200

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_a0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquiv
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

theorem GlobalTheory.IndLineGL.midCol_nhds (hρ : IsSmooth ρ) (w₀ : X) (hw : ∀ w : X, ∃ t : ℂ, w = t • w₀)
    (hδ : IsSmoothChar (relDeltaHalf k c)) :
    {z : Levi k (fun j : Fin 3 => Fin (blk3 m j)) |
      ∀ w : X, midColSrc g ρ ⟨midColDrop k m z, midColDrop_mem g z⟩ w = w} ∈ nhds 1 := by sorry
