-- Prove2me | Theorems.hex_4d.hex_dc.Thm_StabExtentRank_lemma_3_3
-- name    : StabExtentRank.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:55.953699+00:00
-- url     : https://prove2.me/theorems/4ddc3ef8-d44e-59cd-a0d9-7bf199217e68
-- title:
--   Lemma 3.3 — state clustering dichotomy
-- statement:
--   Fix integers $K\ge2$ and $2\le r\le K$, and put $D=(2K)^{4r}$. Let $|v\rangle=\sum_{i=1}^tc_i|s_i\rangle$ with $t\le K$, complex $c_i$ and normalized stabilizer states $|s_i\rangle$. Then either
--
--   1. a stabilizer code of dimension at most $D$ contains at least $r$ of the displayed stabilizer states $|s_i\rangle$, or
--   2. $\Lambda_S(|v\rangle)^2\le D\,\||v\rangle\|^2$. $\quad$(3.2)
--
--   The dichotomy is the induction step of the finite rank–extent bound: either the bound holds outright or a block of $r$ terms can be eliminated.
--
--   Differences from the source:
--   - reading: a stabilizer code contains at least r of the displayed stabilizer states → s_i ∈ C for at least r indices i of the supplied decomposition; reason: the clustering argument works with index sets of the supplied decomposition (p. 12)
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 3.3, p. 12

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 3.3 (State clustering dichotomy; arXiv:2610.06819v1, p. 12). Fix `K ≥ 2`,
`2 ≤ r ≤ K` and `D = (2K)^{4r}`. If `v = ∑_{i=1}^t cᵢ sᵢ` with `t ≤ K` normalized stabilizer
states `sᵢ`, then either a stabilizer code of dimension at most `D` contains at least `r` of the
displayed `sᵢ` (counted by index), or `Λ_S(v)² ≤ D ‖v‖²` (eq. (3.2)). -/
theorem lemma_3_3 {n : ℕ} (K r : ℕ) (hK : 2 ≤ K) (hr : 2 ≤ r) (hrK : r ≤ K) (t : ℕ)
    (ht : t ≤ K) (c : Fin t → ℂ) (s : Fin t → QState n) (hs : ∀ i, IsStabilizerState (s i))
    (v : QState n) (hv : v = ∑ i, c i • s i) :
    (∃ C : Submodule ℂ (QState n), IsStabilizerCode C ∧
        (Module.finrank ℂ C : ℝ) ≤ (2 * (K : ℝ)) ^ (4 * r) ∧ r ≤ countIn s C) ∨
      lamS v ^ 2 ≤ (2 * (K : ℝ)) ^ (4 * r) * normSq v := by sorry

end StabExtentRank
