-- Prove2me | Theorems.hex_63.hex_8f.Thm_PvsNP_CrossingDiagrams_padded_diagonal_markers_require_width
-- name    : PvsNP.CrossingDiagrams.padded_diagonal_markers_require_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T04:54:42.865261+00:00
-- url     : https://prove2.me/theorems/638f32bd-07ad-5945-b482-90c9eabfddd6
-- title:
--   Inserted idle slots and the width of a low-digit-first diagonal marker test
-- statement:
--   There are $N>0$ rows of $N$ slots in numerical order, with exactly one marker in each row, at column equal to the row number. Insert idle slots without changing the order of existing slots. If $g_i$ is the number of inserted idle slots before the $i$th marker, the padded position of that marker is $iN+i+g_i$. Assume the $g_i$ are nondecreasing and each is at most $G$.
--
--   Split a position into its residue modulo $N$ and its quotient by $N$. Suppose a deterministic marker test reads the residue first, enters one of $W$ finite states and then uses the quotient to decide whether the position is marked. Then $$N\le W\left(1+\left\lfloor\frac{N-1+G}{N}\right\rfloor\right).$$ For $N=2^m$ this bounds the width at the $m$-bit cut of a least-significant-bit-first decision diagram.
-- source:
--   The low-bit padding tradeoff for the local visit stream of a native work cell. Related emission diagram comparison problem https://prove2.me/theorems/769b4eda-c02a-5fef-8831-383f6ce5d943 .

import Mathlib

set_option autoImplicit false

theorem PvsNP.CrossingDiagrams.padded_diagonal_markers_require_width {State : Type*} [Fintype State]
    (N G : ℕ) (positive : 0 < N) (idleBefore : Fin N → ℕ)
    (monotoneIdle : Monotone idleBefore) (idleBudget : ∀ i, idleBefore i ≤ G)
    (readLow : ℕ → State) (readsMarker : State → ℕ → Bool)
    (exact : ∀ low high : ℕ, low < N →
      (readsMarker (readLow low) high = true ↔
        ∃ i : Fin N, high * N + low = (i : ℕ) * N + (i : ℕ) + idleBefore i)) :
    N ≤ Fintype.card State * ((N - 1 + G) / N + 1) := by sorry
