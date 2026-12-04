-- Prove2me | Theorems.hex_72.hex_41.Thm_GlobalTheory_WachPlace_filtration_of_chain
-- name    : GlobalTheory.WachPlace.filtration_of_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:58:20.495194+00:00
-- url     : https://prove2.me/theorems/72417086-f800-5368-afd5-a8f3e4802446
-- title:
--   Wach Place: filtration of chain
-- statement:
--   The Wach Place construction uses the filtration of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L160-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L160-L221

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace

theorem GlobalTheory.WachPlace.filtration_of_chain {F : Type} [Field F] {ι : Type} (σ : Equiv.Perm ι) {l n t R : ℕ} (hl : 0 < l) (un : F⟦X⟧)
    (P D : ι → Mx F⟦X⟧ n n) (Pψ Dψ : Fin t → ι → Mx F⟦X⟧ 1 1) (rs : Fin t → Fin R) (dim : Fin (R + 1) → ℕ)
    (y : ι → Slot F n t R) (h0 : dim 0 = 0) (hR : dim (Fin.last R) = n)
    (hs : ∀ s, dim (rs s).succ = dim (rs s).castSucc + 1)
    (hy : ∀ i, (y i).Chain (y (σ i)) l un (P i) (D i) (fun s => Pψ s i) (fun s => Dψ s i) rs dim) :
    ∃ (V : ι → Fin (R + 1) → Submodule (LaurentSeries F) (Fin n → LaurentSeries F))
      (e : ι → Fin t → Fin n → F⟦X⟧) (m : ι → Fin t → ℤ),
      (∀ i, V i 0 = ⊥ ∧ V i (Fin.last R) = ⊤ ∧ Monotone (V i)) ∧
      (∀ k i j, Module.finrank (LaurentSeries F) (V i k) = Module.finrank (LaurentSeries F) (V j k)) ∧
      (∀ i k v, vecL v ∈ V (σ i) k → vecL ((P i).mulVec fun a => frob0 l (v a)) ∈ V i k) ∧
      (∀ i k v, vecL v ∈ V i k → vecL ((1 + (X : F⟦X⟧) • D i).mulVec fun a => gam0 0 un (v a)) ∈ V i k) ∧
      (∀ i s, vecL (e i s) ∉ V i (rs s).castSucc ∧
        V i (rs s).succ = V i (rs s).castSucc ⊔ Submodule.span (LaurentSeries F) {vecL (e i s)}) ∧
      (∀ i s, (((X : F⟦X⟧) : LaurentSeries F) ^ m i s) • vecL ((P i).mulVec fun a => frob0 l (e (σ i) s a)) -
        (((X : F⟦X⟧) : LaurentSeries F) ^ ((l : ℤ) * m (σ i) s) * ((Pψ s i 0 0 : F⟦X⟧) : LaurentSeries F)) •
          vecL (e i s) ∈ V i (rs s).castSucc) ∧
      ∀ i s, (((X : F⟦X⟧) : LaurentSeries F) ^ m i s) •
          vecL ((1 + (X : F⟦X⟧) • D i).mulVec fun a => gam0 0 un (e i s a)) -
        (((gamSer 0 un : F⟦X⟧) : LaurentSeries F) ^ m i s *
          ((1 + X * Dψ s i 0 0 : F⟦X⟧) : LaurentSeries F)) • vecL (e i s) ∈ V i (rs s).castSucc := by sorry
