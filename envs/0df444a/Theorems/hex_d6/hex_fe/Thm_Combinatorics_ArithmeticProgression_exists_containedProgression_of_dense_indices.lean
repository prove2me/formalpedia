-- Prove2me | Theorems.hex_d6.hex_fe.Thm_Combinatorics_ArithmeticProgression_exists_containedProgression_of_dense_indices
-- name    : Combinatorics.ArithmeticProgression.exists_containedProgression_of_dense_indices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:09.085911+00:00
-- url     : https://prove2.me/theorems/d6fe7eae-3ec3-583b-970d-6ca3c0e8cabc
-- title:
--   Arithmetic Progression: exists contained Progression of dense indices
-- statement:
--   The Arithmetic Progression construction uses the exists contained Progression of dense indices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L180-L225
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L180-L225

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.exists_containedProgression_of_dense_indices (k : ℕ) (hk : 3 ≤ k)
    (δ : ℝ) (hδ : 0 < δ) (m n : ℕ) (hm : densityTheoremBound k δ ≤ m)
    (A : Finset ℕ) (hAn : A ⊆ range n) (p : ℕ × ℕ) (hp : p.2 ≠ 0)
    (hdense : δ * m ≤ #(indicesIn m A p)) :
    ∃ q ∈ containedProgressions k n A,
      ∃ P : ArithmeticProgression ℕ k,
        P.start < m ∧ P.diff < m ∧
        q = (p.1 + P.start * p.2, P.diff * p.2) := by sorry
