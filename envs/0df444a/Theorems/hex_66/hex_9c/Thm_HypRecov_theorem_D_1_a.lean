-- Prove2me | Theorems.hex_66.hex_9c.Thm_HypRecov_theorem_D_1_a
-- name    : HypRecov.theorem_D_1_a
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T17:19:04.933523+00:00
-- url     : https://prove2.me/theorems/669c296a-23bf-56d0-b838-e9612bb7a028
-- title:
--   Theorem D.1(a) — k = 2 recovery sketch
-- statement:
--   **Theorem D.1(a) (recovery of $\mathcal B_2$ at pair order).** There are one randomized one-pass linear sketch and absolute constants $C,c$ such that for all $2\le r\le n$ and $0<\eta<1$, at observation order $q=2$: states, coins and every machine's workspace stay within $C\,nr\,(1+\log_2(nr/\eta))^c$ bits; initialization, subtraction and decoding take at most $C\,(nr(1+\log_2(1/\eta)))^c$ steps, and an update with increment $\Delta$ at most $C\,(nr(1+\log_2(1/\eta))(1+\mathrm{bitlen}\,\Delta))^c$; and for every simple $r$-uniform $H$ on $n$ vertices and every valid pair-projection stream of $H$, fixed before the coins, with probability at least $1-\eta$ the decoder outputs every edge of $\mathcal B_2(H)$ exactly once and nothing else.
--
--   This is exactly the first conjunct of Theorem D.1 (`HypRecov.theorem_D_1`); the machine model, the linear-sketch reading and the encodings are those of `SketchGuarantee` with $w=nr$, as described for Theorem D.1.
-- source:
--   Zhang, Chen, Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 submission (manuscript sha256 719dcfff4dc2eba2d8c5a3c51679a08cfb11f076546dea963c6376a2b9da2c82), Theorem D.1, p.37 (PDF p.38)

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_68.hex_f5.Def_HypRecov_IsCorrect
import Definitions.hex_64.hex_89.Def_HypRecov_SketchGuarantee

namespace HypRecov

/-- **Theorem D.1(a) (Automatic recovery of bridge hyperedges), the recovery part.** Zhang, Chen,
Shen, *Hypergraph Recovery from Anonymous Projection Streams*, STOC 2027 submission (manuscript
sha256 719dcfff…), Theorem D.1, p.37 (PDF p.38): "Let H be a simple r-uniform hypergraph on n
vertices, where r ≥ 2. From an integer stream whose terminal state is the complete anonymous pair
projection of H, a randomized one-pass algorithm recovers ℬ_2(H) using Õ(nr) bits, including all
random descriptions and decoding workspace, in polynomial time. Its success probability is at least
1 − η."

There are one linear sketch (four TM2 machines and coin sizes) and constants `C, c` such that for
all `2 ≤ r ≤ n` and `0 < η < 1`, at order `q = 2` (and `k = 2`), with space `C·nr·(1 + log₂(nr/η))^c`
bits and time `C·(nr(1 + log₂(1/η)))^c` (update: times the increment's bit length inside the power),
the decoder outputs exactly `ℬ_2(H)`, each edge once, with probability at least `1 − η` for every
valid pair-projection stream. This is exactly the first conjunct of `HypRecov.theorem_D_1`.

**Formalization Note.** The machine model is that of `SketchGuarantee` with `w = nr`. The theorem
prints no range for `η`; every `η ∈ (0, 1)` is covered. The linear-sketch clauses (state a function of
the net counts, subtraction machine) are included because the construction is linear (Lemma B.1, the
pair registers modulo a prime, p.38). -/
theorem theorem_D_1_a :
    ∃ (A : LinearSketch) (C c : ℕ), ∀ (n r : ℕ) (η : ℝ), 2 ≤ r → r ≤ n → 0 < η → η < 1 →
      SketchGuarantee A C c n r 2 (n * r) η 2 (fun E out => IsCorrectList E 2 out) := by sorry

end HypRecov
