-- Prove2me | Theorems.hex_71.hex_f7.Thm_StabExtentRank_lemma_4_6
-- name    : StabExtentRank.lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:40.92548+00:00
-- url     : https://prove2.me/theorems/71f77060-3369-5970-bb38-1cfdd7231505
-- title:
--   Lemma 4.6 — eliminating a block (corrected: bound b ≥ 0)
-- statement:
--   Let $|v\rangle=\sum_{i=1}^tc_i|s_i\rangle$ with normalized stabilizer states $|s_i\rangle$ on $2n$ qubits of deficit at most $a$, and suppose a stabilizer code $C$ of dimension at most $D$ contains at least $r$ of the $|s_i\rangle$. Let $b\ge0$ and suppose every vector $|w\rangle$ expressible using at most $t-r$ stabilizer states of deficit at most $a+1$ satisfies $\Lambda_M(|w\rangle)^2\le2^{a+1}b\,\||w\rangle\|^2$. Then
--   $$\Lambda_M(|v\rangle)^2\le2^a(D+4b)\,\||v\rangle\|^2.$$
--
--   This gives the recurrence $b_t=D+4b_{t-r}$ of Theorem 4.7.
--
--   Differences from the source:
--   - correction: b arbitrary → 0 ≤ b; reason: for t = r the hypothesis holds for every b; with b < 0, v = s a deficit-0 stabilizer state, C its ray (D = 1) and r = t = 1 the conclusion Λ_M(s)² = 1 ≤ 1 + 4b fails. The proof writes √b
--   - reading: every vector expressible using at most t − r stabilizers of deficit at most a + 1 → every combination of m ≤ t − r stabilizer states of deficit ≤ a + 1; reason: as in Lemma 3.4
--   - encoding: a deficit bound a → a ∈ ℕ; reason: the deficit is an integer
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 4.6, p. 16

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_97.hex_90.Def_StabExtentRank_Choi

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 4.6 (Eliminating a block; arXiv:2610.06819v1, p. 16). Let `v = ∑_{i=1}^t cᵢ sᵢ` with
normalized stabilizer states `sᵢ` on `2n` qubits of deficit at most `a`, and let a stabilizer code
`C` of dimension at most `D` contain at least `r` of the `sᵢ`. If every vector `w` expressible with
at most `t - r` stabilizer states of deficit at most `a + 1` satisfies
`Λ_M(w)² ≤ 2^{a+1} b ‖w‖²` (with `b ≥ 0`), then `Λ_M(v)² ≤ 2^a (D + 4b) ‖v‖²`. -/
theorem lemma_4_6 {n : ℕ} (D b : ℝ) (hb : 0 ≤ b) (a r t : ℕ) (c : Fin t → ℂ)
    (s : Fin t → QState (n + n)) (hs : ∀ i, IsStabilizerState (s i))
    (hsa : ∀ i, deficit (s i) ≤ a) (v : QState (n + n)) (hv : v = ∑ i, c i • s i)
    (C : Submodule ℂ (QState (n + n))) (hC : IsStabilizerCode C)
    (hdim : (Module.finrank ℂ C : ℝ) ≤ D) (hcount : r ≤ countIn s C)
    (hrec : ∀ m : ℕ, m ≤ t - r → ∀ (c' : Fin m → ℂ) (s' : Fin m → QState (n + n)),
      (∀ j, IsStabilizerState (s' j)) → (∀ j, deficit (s' j) ≤ a + 1) →
      lamM (∑ j, c' j • s' j) ^ 2 ≤ (2 : ℝ) ^ (a + 1) * b * normSq (∑ j, c' j • s' j)) :
    lamM v ^ 2 ≤ (2 : ℝ) ^ a * (D + 4 * b) * normSq v := by sorry

end StabExtentRank
