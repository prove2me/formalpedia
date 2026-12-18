-- Prove2me | Theorems.hex_b5.hex_33.Thm_SparseWinLose_Chain_sortK
-- name    : SparseWinLose.Chain.sortK
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:19:31.78349+00:00
-- url     : https://prove2.me/theorems/b5338f47-0065-513d-9e09-a5ebfbd7da26
-- title:
--   Sorting the columns that contain $K$ first is a reduction
-- statement:
--   The column-ordering assumption of the type one simulation is a polynomial-time reduction.
--
--   Let $p, q$ be side patterns for the two players, and let $K$ be a rational number. Assume that $p$ is invariant under permuting the columns of the row player's matrix and that $q$ is invariant under permuting the rows of $B^{\top}$ (equivalently, the columns of $B$). Then for every approximation function $\varepsilon$, finding an $\varepsilon$-WSNE of a game in the class $\mathrm{Gm}(p,q)$ reduces in polynomial time to finding an $\varepsilon$-WSNE of a game $(A,B)$ in the same class which in addition satisfies
--
--   $$
--   \exists k:\quad k \le m \ \text{ and, for every column } j,\quad j < k \iff \text{column } j \text{ of } A \text{ contains the value } K .
--   $$
--
--   The reduction applies one column permutation to both matrices, moving the columns of $A$ that contain $K$ to the front while keeping the relative order inside each group; a WSNE of the permuted game is mapped back by permuting the column player's strategy with the inverse permutation.
--
--   Section 6.1 of the paper states: "We assume, without loss of generality, that the columns of A that do not contain a value K come after the other columns of A, and we use k to denote the index of the first column of A that does not contain a value K." This theorem proves that this assumption costs only a polynomial-time reduction, so the simulation results can be applied to arbitrary games of the class.
--
--   **Formalization Note** $\mathrm{GameWSNE}$ and $\mathrm{Gm}$ are the platform definitions in `Definitions.Def_SparseWinLose_Chain`; the ordered condition is `TypeOne.KColsFirst K k A` of `Definitions.Def_SparseWinLose_TypeOneSim`.
-- source:
--   The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.1, p. 14 (PDF 16): "We assume, without loss of generality, that the columns of A that do not contain a value K come after the other columns of A"

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem sortK (K : ℚ) (p q : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop)
    (hp : ∀ (n m : ℕ) (M : Fin n → Fin m → ℝ) (τ : Fin m ≃ Fin m), p n m M →
      p n m (fun i j => M i (τ j)))
    (hq : ∀ (n m : ℕ) (M : Fin n → Fin m → ℝ) (τ : Fin n ≃ Fin n), q n m M →
      q n m (fun i j => M (τ i) j))
    (ε : ℕ → ℝ) :
    CardinalMatching.SearchReduces (GameWSNE (Gm p q) ε)
      (GameWSNE (Gm (fun n m A => p n m A ∧ ∃ k, TypeOne.KColsFirst (K : ℝ) k A) q) ε) := by sorry

end SparseWinLose.Chain
