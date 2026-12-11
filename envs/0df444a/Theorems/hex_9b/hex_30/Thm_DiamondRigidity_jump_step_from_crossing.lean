-- Prove2me | Theorems.hex_9b.hex_30.Thm_DiamondRigidity_jump_step_from_crossing
-- name    : DiamondRigidity.jump_step_from_crossing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:39:58.619314+00:00
-- url     : https://prove2.me/theorems/9b3079ee-e714-54f8-8b37-3ee529837f18
-- title:
--   Jump step from crossing: **Exact Hypergrid Jump-Step Descent Theorem (General `∏_{i=1}^n [t_i]`, Lemma 3.1):**
-- statement:
--   **Exact Hypergrid Jump-Step Descent Theorem (General `∏_{i=1}^n [t_i]`, Lemma 3.1):**
--     Given any crossing pair `(b, d) ∈ F × F` with `b < d`, `b i < r`, and `r ≤ d i`
--     in a diamond-saturated family `F ⊆ ∏_{i=1}^n [t_i]` containing `0`, bounded-rank
--     induction constructs `u ∈ F` with `u i < r` and `setCoord u i r ∈ F`!
--     Notice that for `t_i = 2` (the Boolean cube `2^[n]`, `r = 1`), `u i < 1` forces
--     `u i = 0`, recovering the exact single-bit Coordinate-Step Lemma (`u, u ∪ {i} ∈ F`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.jump_step_from_crossing` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L401-L506

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.jump_step_from_crossing {n : Nat} {dims : Fin n → Nat}
    {F : GridPt n → Prop} (hFdec : ∀ x, Decidable (F x))
    (hsat : DiamondSaturated (gridPoset n) (InGrid dims) F)
    (h0F : F (gridZero n))
    (i : Fin n) (r : Nat) (hr2 : r < dims i) :
    ∀ k : Nat, ∀ b d : GridPt n,
      F b → F d → (gridPoset n).lt b d → b i < r → r ≤ d i →
      sumFin n (fun j => dims j - 1) ≤ sumFin n b + k →
      ∃ u : GridPt n, F u ∧ F (setCoord u i r) ∧ u i < r := by sorry
