-- Prove2me | Theorems.hex_96.hex_6f.Thm_LL_Decomp577b_minor_prime_square_sup
-- name    : LL_Decomp577b.minor_prime_square_sup
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-04T22:38:13.150631+00:00
-- url     : https://prove2.me/theorems/966f1612-8465-5f5a-b0c9-2bb68bb05688
-- title:
--   Minor arc bound $T(\alpha)\ll n^{7/16+\varepsilon}$ for the prime square sum
-- statement:
--   For all reals $C>1$ and $\varepsilon>0$ there are a real $K\ge0$ and a natural number $N_0$ such that for all naturals $n_1,n$ with $N_0\le n\le n_1\le Cn$ and every real $x$ outside $\mathrm{majorOne}(n_1,n)$, $|T(n_1,n,x)|\le K\,n^{7/16+\varepsilon}$.
-- source:
--   L. Hu, Acta Arith. 2019, page 195, citing Hu and Liu, Lemma 2.5; Kumchev's minor arc bound for prime square Weyl sums

import Mathlib
import Definitions.hex_a2.hex_09.Def_LL_Decomp577b_logScale
import Definitions.hex_ff.hex_7c.Def_LL_Decomp577b_L
import Definitions.hex_1e.hex_45.Def_LL_Decomp577b_cutoff
import Definitions.hex_3f.hex_37.Def_LL_Decomp577b_e
import Definitions.hex_fe.hex_4f.Def_LL_Decomp577b_T
import Definitions.hex_9e.hex_ba.Def_LL_Decomp577b_arcP
import Definitions.hex_3a.hex_bb.Def_LL_Decomp577b_arcQ
import Definitions.hex_1a.hex_45.Def_LL_Decomp577b_majorOne

open Finset Real MeasureTheory Filter Topology

namespace LL_Decomp577b
theorem minor_prime_square_sup (C ε : ℝ) (hC : 1 < C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n₁ n : ℕ,
      N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n → ∀ x : ℝ,
      x ∉ majorOne n₁ n → ‖T n₁ n x‖ ≤ K * (n : ℝ) ^ (7 / 16 + ε : ℝ) := by sorry
end LL_Decomp577b
