-- Prove2me | Theorems.hex_bf.hex_00.Thm_RamanujanLiftTower136_Tower_norm_P_ideals_are_lines
-- name    : RamanujanLiftTower136.Tower.norm_P_ideals_are_lines
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:23:31.46379+00:00
-- url     : https://prove2.me/theorems/bf00517b-3f78-52c8-8e97-03d461112acc
-- title:
--   Lemma 4.1 (local step): right ideals of $M_2(\mathbb F_p)$ of size $p^2$ are column-in-a-line ideals
-- statement:
--   This formalizes the local step in the proof of Lemma 4.1: at $P$ the order is a full matrix ring, and the right ideals of reduced norm $P$ are the sets of matrices whose columns reduce into a prescribed line of $\mathbb F_p^2$.
--
--   **Setting.** Let $p$ be prime. An integral right ideal $J$ of $M_2(\mathbb Z_p)$ with $\mathrm{nrd}(J)=p\mathbb Z_p$ contains $pM_2(\mathbb Z_p)$, so it is determined by its image $\bar J\subseteq M_2(\mathbb F_p)$. That image is a right ideal of index $p^2$, i.e. of cardinality $p^2$. For a line $L\subseteq\mathbb F_p^2$ (a one-dimensional linear subspace) put
--   $$I_L=\{M\in M_2(\mathbb F_p):\ \text{both columns of }M\text{ lie in }L\}.$$
--
--   **Statement.**
--
--   1. For every line $L$, the set $I_L$ is closed under addition and under right multiplication by arbitrary matrices, and $|I_L|=p^2$.
--
--   2. Conversely, let $S\subseteq M_2(\mathbb F_p)$ be an additive subgroup closed under right multiplication by $M_2(\mathbb F_p)$ with $|S|=p^2$. Then there is exactly one line $L$ with $S=I_L$.
--
--   Thus right ideals of reduced norm $P$ correspond bijectively to the $p+1$ lines of $\mathbb F_p^2$. This is the count of norm-$P$ ideal neighbors used in Lemma 4.1 and in the definition of the Hecke operator $T_P$.
--
--   **Formalization Note** The $j$-th column of $M$ is the vector `fun i => M i j`; lines are submodules of `Fin 2 → ZMod p` of `finrank` one.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 4, proof of Lemma 4.1: 'Integral locally principal right E0-ideals of reduced norm P are indexed by the lines in F_p^2. Indeed, at P the order is a full matrix ring, and such a right ideal consists of matrices whose columns reduce into a prescribed line.'

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.Basic

namespace RamanujanLiftTower136.Tower
theorem norm_P_ideals_are_lines :
    ∀ (p : ℕ) [Fact p.Prime],
    (∀ L : Submodule (ZMod p) (Fin 2 → ZMod p), Module.finrank (ZMod p) L = 1 →
      (∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ j, (fun i => M i j) ∈ L) →
        (∀ j, (fun i => N i j) ∈ L) → ∀ j, (fun i => (M + N) i j) ∈ L) ∧
      (∀ M A : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ j, (fun i => M i j) ∈ L) →
        ∀ j, (fun i => (M * A) i j) ∈ L) ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod p) // ∀ j, (fun i => M i j) ∈ L} = p ^ 2) ∧
    (∀ S : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ M ∈ S, ∀ A, M * A ∈ S) →
      Nat.card S = p ^ 2 →
      ∃! L : Submodule (ZMod p) (Fin 2 → ZMod p), Module.finrank (ZMod p) L = 1 ∧
        ∀ M, M ∈ S ↔ ∀ j, (fun i => M i j) ∈ L) := by sorry
end RamanujanLiftTower136.Tower
