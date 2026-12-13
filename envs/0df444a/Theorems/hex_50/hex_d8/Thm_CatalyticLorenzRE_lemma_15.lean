-- Prove2me | Theorems.hex_50.hex_d8.Thm_CatalyticLorenzRE_lemma_15
-- name    : CatalyticLorenzRE.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:45.145986+00:00
-- url     : https://prove2.me/theorems/50d8abf0-965e-512b-8906-ba0e99936051
-- title:
--   Lemma 15 — classical additivity + 𝔻((1,0)‖(1/2,1/2)) = 1 ⇒ normalization and expansibility
-- statement:
--   **Lemma 15.** A real-valued classical divergence, monotone under the classical Lorenz order, additive on independent finite classical pairs ($\mathbb D(X\otimes Y)=\mathbb D(X)+\mathbb D(Y)$), with $\mathbb D((1,0)\|(1/2,1/2))=1$, satisfies $\mathbb D(1\|1)=0$ and expansibility on uniform distributions.
--
--   Differences from the source:
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: (29) for all k, m ∈ ℕ → k ⩾ 1, m ⩾ 0 (`ExpansibleUnif`, with `Fin.append` for u_k ⊕ 0_m); reason: u_k is defined only for k ⩾ 1; m = 0 is trivial
--   - encoding: classical Lorenz divergence; independent pairs X ⊗ Y → `ClassLorenzMono`; `IsAdditiveCl` with the product pair `CPair.tensor` on Fin (n·m); reason: the classical Lorenz order and product pair
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 15, p. 17

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 15** (Additivity implies expansibility; arXiv:2607.01712v4, Lemma 15, p. 17). A
real-valued classical Lorenz divergence that is additive on independent pairs and satisfies
`𝔻((1,0)‖(1/2,1/2)) = 1` obeys `𝔻(1‖1) = 0` and expansibility on uniform distributions. -/
theorem lemma_15 (D : CPair → ℝ) (hmono : ClassLorenzMono D) (hadd : IsAdditiveCl D)
    (hbit : D (CPair.binary (1 / 2)) = 1) :
    D CPair.one = 0 ∧ ExpansibleUnif D := by sorry

end CatalyticLorenzRE
