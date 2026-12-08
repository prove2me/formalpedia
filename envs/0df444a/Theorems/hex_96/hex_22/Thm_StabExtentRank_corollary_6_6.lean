-- Prove2me | Theorems.hex_96.hex_22.Thm_StabExtentRank_corollary_6_6
-- name    : StabExtentRank.corollary_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:09.95971+00:00
-- url     : https://prove2.me/theorems/96229b9d-420d-5baa-91b6-63b9aaadacfa
-- title:
--   Corollary 6.6 — the quantitative rank–fidelity conjecture
-- statement:
--   There is a universal constant $C>0$ such that every normalized state $|\psi\rangle$ of stabilizer rank at most $k$ satisfies
--   $$F_S(|\psi\rangle)\ge\frac{2^{-k}}{C}.$$
--   In fact there is a universal $c>0$ with $F_S(|\psi\rangle)\ge2^{-c\sqrt{k\log_2(k+1)}}$ for every $k\ge1$.
--
--   This resolves the quantitative conjecture of Mehraban and Tahmasbi with a square-root improvement in the exponent.
--
--   Differences from the source:
--   - reading: a universal constant C; 2^{−O(√(k log(k+1)))} → ∃ C > 0 before n, k, ψ; ∃ c > 0 with 2^{−c√(k log₂(k+1))}; reason: the meaning of the constants; C must be positive for 2^{−k}/C to be a bound
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Corollary 6.6, p. 21

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Corollary 6.6 (The quantitative rank–fidelity conjecture; arXiv:2610.06819v1, p. 21). There
is a universal constant `C > 0` such that every normalized state `ψ` of stabilizer rank at most
`k` satisfies `F_S(ψ) ≥ 2^{-k}/C`; in fact `F_S(ψ) ≥ 2^{-O(√(k log(k+1)))}`. -/
theorem corollary_6_6 :
    (∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (ψ : QState n), normSq ψ = 1 → stabRank ψ ≤ k →
      (2 : ℝ) ^ (-(k : ℝ)) / C ≤ stabFid ψ) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ), 1 ≤ k → ∀ ψ : QState n, normSq ψ = 1 → stabRank ψ ≤ k →
      (2 : ℝ) ^ (-(c * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1)))) ≤ stabFid ψ) := by sorry

end StabExtentRank
