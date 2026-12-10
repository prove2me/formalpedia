-- Prove2me | Theorems.hex_d7.hex_40.Thm_BipartiteQS_SchurWeyl_lemma_1_11
-- name    : BipartiteQS.SchurWeyl.lemma_1_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:04:07.82449+00:00
-- url     : https://prove2.me/theorems/d7400d81-b99f-5482-9f6c-a1d7085c0387
-- title:
--   Lemma 1.11 — if no two numbers share a row of $T$ and a column of $gT$, then $g=rc$ with $r\in R(T)$, $c\in C(T)$
-- statement:
--   Let $T$ be a standard Young tableau of frame $\lambda\vdash k$, let $g\in S_k$ and $T'=gT$. If no two distinct integers lie in the same row of $T$ and also in the same column of $T'$, then $g=rc$ for some $r\in R(T)$ and $c\in C(T)$. In particular, if $g\neq rc$ for all $r\in R(T)$, $c\in C(T)$, then there is a transposition $t\in R(T)$ with $g^{-1}tg\in C(T)$.
--
--   Differences from the source:
--   - reading: “g = rc for some transpositions r ∈ R(T) and c ∈ C(T)”; “there is an element t ∈ R(T) with g⁻¹tg ∈ C(T)” → g = r c with r ∈ R(T), c ∈ C(T) arbitrary permutations; t = swap a b, a ≠ b, a transposition; reason: the proof constructs r = r_d⋯r_1 and c, which are products, not transpositions; the “in particular” element is used as a transposition in the proof of Lemma 1.12 (p. 12) — with t = 1 the printed claim would be vacuous
--   - generalization: T′ = gT with T′ standard (“throughout … T and T′ are standard”, p. 11) → every g ∈ S_k, so T′ = gT is any numbering of the frame; reason: the proof of Lemma 1.12 applies the lemma to arbitrary g; it specializes to standard T′
--   - encoding: numbers 1, …, k; frames λ ⊢ k → numbers in Fin k (0-based); frames as nonincreasing k-tuples with sum k; T′ = gT as T.trans g; reason: same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 1.11, p. 12

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Lemma 1.11** (Christandl, arXiv:quant-ph/0604183v1, p. 12). Let `T` be a standard Young
tableau of frame `λ ⊢ k` and `T' = g T` for `g ∈ S_k`. If there are no two (distinct) integers that
are in the same row of `T` and also in the same column of `T'`, then `g = r c` for some
`r ∈ R(T)` and `c ∈ C(T)`. In particular, if `g ≠ r c` for all such `r, c`, then there is a
transposition `t ∈ R(T)` with `g⁻¹ t g ∈ C(T)`. -/
theorem lemma_1_11 (k : ℕ) (fr : Frame k k) (T : StdTableau fr) (g : Equiv.Perm (Fin k)) :
    ((∀ a b : Fin k, a ≠ b → rowOf T.1 a = rowOf T.1 b →
        colOf (T.1.trans g) a ≠ colOf (T.1.trans g) b) →
      ∃ r ∈ rowGroup T.1, ∃ c ∈ colGroup T.1, g = r * c) ∧
    ((¬ ∃ r ∈ rowGroup T.1, ∃ c ∈ colGroup T.1, g = r * c) →
      ∃ a b : Fin k, a ≠ b ∧ Equiv.swap a b ∈ rowGroup T.1 ∧
        g⁻¹ * Equiv.swap a b * g ∈ colGroup T.1) := by sorry

end BipartiteQS.SchurWeyl
