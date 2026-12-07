-- Prove2me | Theorems.hex_66.hex_4d.Thm_CityROM_merkle_correct
-- name    : CityROM.merkle_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:52.935484+00:00
-- url     : https://prove2.me/theorems/664da83d-e694-5ee5-a5d5-3b62d9cbe59d
-- title:
--   Merkle puzzles in the random-oracle model are correct
-- statement:
--   Let $H:D\to R$ be a uniformly random function on finite sets with $R$ nonempty, and $N=|D|$. Alice samples $x\in D^n$ uniformly and sends $a_i=H(x_i)$; Bob samples $y\in D^n$ uniformly, takes the first $j$ with $H(y_j)\in\{a_1,\dots,a_n\}$ and the first $i$ with $a_i=H(y_j)$, and sends $i$. The parties agree if such $(i,j)$ exists and $x_i=y_j$. Then
--   $$\Pr[\text{agree}]\ \ge\ \frac{n^2}{N}-\frac{n^4}{2N^2}-\frac{n^2}{|R|}.$$
--   For $N=n^2$ and $|R|\ge4n^2$ this is at least $1/4$, with $n$ oracle queries per party.
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   R. C. Merkle, Secure communications over insecure channels, CACM 21(4), 1978, https://doi.org/10.1145/359460.359473; B. Barak, M. Mahmoody-Ghidary, Merkle puzzles are optimal, CRYPTO 2009, https://eprint.iacr.org/2008/032, §1 (the scheme in the random-oracle model)

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **Merkle puzzles: correctness.** With `n` queries per party, domain size `N = |D|` and
nonempty range `R`, the parties agree on a key with probability at least
`n²/N − n⁴/(2N²) − n²/|R|` (at least `1/4` when `N = n²` and `|R| ≥ 4n²`). -/
theorem merkle_correct (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    [Nonempty R] (n : ℕ) :
    (n : ℝ) ^ 2 / Fintype.card D - (n : ℝ) ^ 4 / (2 * (Fintype.card D : ℝ) ^ 2) -
        (n : ℝ) ^ 2 / Fintype.card R ≤ mpCorrect D R n := by
  sorry

end CityROM
