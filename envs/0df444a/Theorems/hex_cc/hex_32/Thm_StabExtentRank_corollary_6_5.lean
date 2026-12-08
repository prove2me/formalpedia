-- Prove2me | Theorems.hex_cc.hex_32.Thm_StabExtentRank_corollary_6_5
-- name    : StabExtentRank.corollary_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:10.069022+00:00
-- url     : https://prove2.me/theorems/cc326267-13c5-5836-a2a9-d6bd46db3e71
-- title:
--   Corollary 6.5 — exponentially small target overlap
-- statement:
--   Fix $0<q<p<1$. Suppose normalized targets $|\phi_n\rangle$ have $F_S(|\phi_n\rangle)\le q^n$ and normalized $|v_n\rangle$ satisfy $|\langle\phi_n,v_n\rangle|^2\ge p^n$ for every $n$. Then
--   $$\chi(|v_n\rangle)=\Omega_{p,q}\Big(\frac{n^2}{\log n}\Big):$$
--   there are $c>0$ and $N$, depending only on $p,q$, with $\chi(|v_n\rangle)\ge cn^2/\log_2n$ for all $n\ge N$.
--
--   Differences from the source:
--   - generalization: normalized targets ϕ_n and v_n (n-indexed, number of qubits unspecified) → ϕ_n, v_n live on any number m_n of qubits, and c, N are uniform over all such sequences; reason: the proof is dimension-free; taking m_n = n gives the paper's statement
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Corollary 6.5, p. 21

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Corollary 6.5 (Exponentially small target overlap; arXiv:2610.06819v1, p. 21). Fix
`0 < q < p < 1`. If normalized targets `ϕ_n` have `F_S(ϕ_n) ≤ q^n` and normalized `v_n` satisfy
`|⟨ϕ_n, v_n⟩|² ≥ p^n`, then `χ(v_n) = Ω_{p,q}(n² / log n)`; the constants depend only on `p, q`
and `ϕ_n, v_n` may live on any number `m_n` of qubits. -/
theorem corollary_6_5 :
    ∀ p q : ℝ, 0 < q → q < p → p < 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (m : ℕ → ℕ) (ϕ v : (n : ℕ) → QState (m n)),
        (∀ n, normSq (ϕ n) = 1) → (∀ n, normSq (v n) = 1) →
        (∀ n, stabFid (ϕ n) ≤ q ^ n) → (∀ n, p ^ n ≤ ‖inner (ϕ n) (v n)‖ ^ 2) →
        ∀ n : ℕ, N ≤ n → c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (stabRank (v n) : ℝ) := by sorry

end StabExtentRank
