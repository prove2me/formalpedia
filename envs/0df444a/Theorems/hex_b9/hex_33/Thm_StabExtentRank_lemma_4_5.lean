-- Prove2me | Theorems.hex_b9.hex_33.Thm_StabExtentRank_lemma_4_5
-- name    : StabExtentRank.lemma_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:38.613404+00:00
-- url     : https://prove2.me/theorems/b933c7ba-5967-5ba8-a013-da339a8fb86c
-- title:
--   Lemma 4.5 — weighted clustering dichotomy
-- statement:
--   Fix $K\ge2$, $2\le r\le K$ and $D=(2K)^{4r}$. Let $|v\rangle=\sum_{i=1}^tc_i|s_i\rangle$ with $t\le K$, where each $|s_i\rangle$ is a normalized stabilizer state on $2n$ qubits of deficit at most $a$ across the balanced cut. Then either a stabilizer code of dimension at most $D$ contains at least $r$ of the displayed $|s_i\rangle$, or
--   $$\Lambda_M(|v\rangle)^2\le2^aD\,\||v\rangle\|^2.$$
--
--   It is the operator analogue of Lemma 3.3.
--
--   Differences from the source:
--   - reading: a stabilizer code contains at least r of the displayed stabilizer states → s_i ∈ C for at least r indices i; reason: as in Lemma 3.3
--   - encoding: a deficit bound a → a ∈ ℕ; reason: the deficit is an integer, so a real bound can be replaced by its floor
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 4.5, p. 16

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_97.hex_90.Def_StabExtentRank_Choi

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 4.5 (Weighted clustering dichotomy; arXiv:2610.06819v1, p. 16). Fix `K ≥ 2`,
`2 ≤ r ≤ K`, `D = (2K)^{4r}`. Let `v = ∑_{i=1}^t cᵢ sᵢ` with `t ≤ K`, each `sᵢ` a normalized
stabilizer state on `2n` qubits of deficit at most `a`. Then either a stabilizer code of
dimension at most `D` contains at least `r` of the displayed `sᵢ`, or `Λ_M(v)² ≤ 2^a D ‖v‖²`. -/
theorem lemma_4_5 {n : ℕ} (K r : ℕ) (hK : 2 ≤ K) (hr : 2 ≤ r) (hrK : r ≤ K) (a t : ℕ)
    (ht : t ≤ K) (c : Fin t → ℂ) (s : Fin t → QState (n + n))
    (hs : ∀ i, IsStabilizerState (s i)) (hsa : ∀ i, deficit (s i) ≤ a)
    (v : QState (n + n)) (hv : v = ∑ i, c i • s i) :
    (∃ C : Submodule ℂ (QState (n + n)), IsStabilizerCode C ∧
        (Module.finrank ℂ C : ℝ) ≤ (2 * (K : ℝ)) ^ (4 * r) ∧ r ≤ countIn s C) ∨
      lamM v ^ 2 ≤ (2 : ℝ) ^ a * (2 * (K : ℝ)) ^ (4 * r) * normSq v := by sorry

end StabExtentRank
