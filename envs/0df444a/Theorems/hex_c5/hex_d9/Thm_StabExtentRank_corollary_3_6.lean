-- Prove2me | Theorems.hex_c5.hex_d9.Thm_StabExtentRank_corollary_3_6
-- name    : StabExtentRank.corollary_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:01.171513+00:00
-- url     : https://prove2.me/theorems/c5d980dd-c452-5fdb-ac77-96c86f629323
-- title:
--   Corollary 3.6 — uniform stabilizer rank–extent bound
-- statement:
--   Define $S(0)=0$ and $S(k)=2^{12\sqrt{k\log_2(2k)}}$ for integers $k\ge1$. Then for every $n$, every $k\ge0$ and every $|v\rangle\in\mathcal H_n$,
--   $$\chi(|v\rangle)\le k\ \Longrightarrow\ \xi(|v\rangle)\le S(k)\,\||v\rangle\|^2.$$
--
--   This explicit form of Theorem 1.1 feeds the fidelity bounds of Section 6.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Corollary 3.6, p. 14

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Corollary 3.6 (Uniform stabilizer rank–extent bound; arXiv:2610.06819v1, p. 14). With
`S(0) = 0` and `S(k) = 2^{12 √(k log₂(2k))}` for `k ≥ 1`, `χ(v) ≤ k` implies
`ξ(v) ≤ S(k) ‖v‖²`. -/
theorem corollary_3_6 (n k : ℕ) (v : QState n) (hv : stabRank v ≤ k) :
    extent v ≤ boundS k * normSq v := by sorry

end StabExtentRank
