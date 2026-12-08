-- Prove2me | Theorems.hex_c3.hex_8f.Thm_StabExtentRank_lemma_3_4
-- name    : StabExtentRank.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:55.970774+00:00
-- url     : https://prove2.me/theorems/c38f994d-541b-5d75-9b0e-eec786130d61
-- title:
--   Lemma 3.4 — state block elimination (corrected: bound b ≥ 0)
-- statement:
--   Let $|v\rangle=\sum_{i=1}^tc_i|s_i\rangle$ be a $t$-term decomposition into normalized stabilizer states, and suppose a stabilizer code of dimension at most $D$ contains at least $r$ of the $|s_i\rangle$. Let $b\ge0$ and suppose every vector $|w\rangle$ with at most $t-r$ stabilizer summands satisfies $\Lambda_S(|w\rangle)^2\le b\,\||w\rangle\|^2$. Then
--   $$\Lambda_S(|v\rangle)^2\le(D+2b)\,\||v\rangle\|^2.$$
--
--   Together with Lemma 3.3 this gives the recurrence $b_t=D+2b_{t-r}$ of Theorem 3.5.
--
--   Differences from the source:
--   - correction: b arbitrary → 0 ≤ b; reason: for t = r the hypothesis on vectors with at most 0 summands is satisfied by every b; with b < 0, v = s one stabilizer state, C its ray (D = 1) and r = t = 1 the conclusion 1 ≤ 1 + 2b fails. The proof writes √b, so b is a nonnegative bound; when t > r the hypothesis already forces b ≥ 1
--   - reading: every vector with at most t − r stabilizer summands → every combination of m ≤ t − r stabilizer states with complex coefficients; reason: a summand is a scalar multiple of a stabilizer state (proof, p. 13)
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 3.4, p. 13

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 3.4 (State block elimination; arXiv:2610.06819v1, p. 13). Let `v = ∑_{i=1}^t cᵢ sᵢ`
be a `t`-term stabilizer decomposition and `C` a stabilizer code of dimension at most `D`
containing at least `r` of the `sᵢ`. If every vector with at most `t - r` stabilizer summands
satisfies `Λ_S(w)² ≤ b ‖w‖²` (with `b ≥ 0`), then `Λ_S(v)² ≤ (D + 2b) ‖v‖²`. -/
theorem lemma_3_4 {n : ℕ} (D b : ℝ) (hb : 0 ≤ b) (r t : ℕ) (c : Fin t → ℂ)
    (s : Fin t → QState n) (hs : ∀ i, IsStabilizerState (s i)) (v : QState n)
    (hv : v = ∑ i, c i • s i) (C : Submodule ℂ (QState n)) (hC : IsStabilizerCode C)
    (hdim : (Module.finrank ℂ C : ℝ) ≤ D) (hcount : r ≤ countIn s C)
    (hrec : ∀ m : ℕ, m ≤ t - r → ∀ (c' : Fin m → ℂ) (s' : Fin m → QState n),
      (∀ j, IsStabilizerState (s' j)) →
      lamS (∑ j, c' j • s' j) ^ 2 ≤ b * normSq (∑ j, c' j • s' j)) :
    lamS v ^ 2 ≤ (D + 2 * b) * normSq v := by sorry

end StabExtentRank
