-- Prove2me | Theorems.hex_6d.hex_43.Thm_GlobalTheory_ColFilt_bijective_of_columns
-- name    : GlobalTheory.ColFilt.bijective_of_columns
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:48.95311+00:00
-- url     : https://prove2.me/theorems/6d434652-698a-5b1f-96b7-4017b8d77dba
-- title:
--   Col Filt: bijective of columns
-- statement:
--   The Col Filt construction uses the bijective of columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L318-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L318-L343

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}

theorem GlobalTheory.ColFilt.bijective_of_columns {L T : CochainComplex C ℤ} {CL CT : ℤ → CochainComplex C ℤ}
    {ιL : ∀ p k t, p + k = t → ((CL p).X k ⟶ L.X t)} {ιT : ∀ p k t, p + k = t → ((CT p).X k ⟶ T.X t)}
    (hL : IsColumns L CL ιL) (hT : IsColumns T CT ιT) {J : Type*} [Finite J] (Ij : J → CochainComplex C ℤ)
    [∀ j, (Ij j).IsStrictlyGE 0] (I : CochainComplex C ℤ) [I.IsStrictlyGE 0] (e : J → ℤ)
    (Φ : ∀ n, (∀ j, Cochain L (Ij j) (n - e j)) →+ Cochain T I n)
    (hd : ∀ n m, n + 1 = m → ∀ α, Φ m (fun j => δ _ _ (α j)) = δ n m (Φ n α))
    (hF : ∀ p n α, (∀ j, α j ∈ van ιL (Ij j) p (n - e j)) → Φ n α ∈ van ιT I p n)
    (hG : ∀ p ≤ 0, ∃ ψ : ∀ m, (∀ j, CohomologyClass (CL p) (Ij j) (m - e j)) → CohomologyClass (CT p) I m,
      (∀ m, Function.Bijective (ψ m)) ∧
      ∀ n m (h : n + p = m) (α : ∀ j, Cochain L (Ij j) (n - e j)), (∀ j, α j ∈ van ιL (Ij j) p (n - e j)) →
        ∀ (a : ∀ j, Cocycle (CL p) (Ij j) (m - e j)) (b : Cocycle (CT p) I m),
          (∀ j, (a j).1 = restr ιL (Ij j) p (n - e j) (m - e j) (by omega) (α j)) →
          b.1 = restr ιT I p n m h (Φ n α) → ψ m (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b)
    (n : ℤ) (φ : (∀ j, CohomologyClass L (Ij j) (n - e j)) → CohomologyClass T I n)
    (hφ : ∀ (a : ∀ j, Cocycle L (Ij j) (n - e j)) (b : Cocycle T I n), b.1 = Φ n (fun j => (a j).1) →
      φ (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b) : Function.Bijective φ := by sorry
