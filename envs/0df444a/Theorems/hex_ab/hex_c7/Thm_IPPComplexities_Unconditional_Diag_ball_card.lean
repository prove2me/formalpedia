-- Prove2me | Theorems.hex_ab.hex_c7.Thm_IPPComplexities_Unconditional_Diag_ball_card
-- name    : IPPComplexities.Unconditional.Diag.ball_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:56.804133+00:00
-- url     : https://prove2.me/theorems/abc7f338-ec16-586d-83b6-ccdef4c2fc82
-- title:
--   Hamming balls of relative radius $1/16$ are small
-- statement:
--   For $n\in\mathbb N$ and $y'\in\{0,1\}^n$, let $B(y')=\{y\in\{0,1\}^n : \delta(y,y')\le 1/16\}$, where $\delta$ is the relative Hamming distance. There is $N_0$ such that for every $n\ge N_0$ and every $y'$,
--
--   $$
--   |B(y')|\le 2^{\lfloor n/2\rfloor}.
--   $$
--
--   In the proof of Theorem 1.1 this bounds the number of strings that a verifier accepting only strings close to a small set can accept.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9), size of Hamming balls

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode

namespace IPPComplexities.Unconditional.Diag

/-- Hamming balls of relative radius 1/16 have at most `2^(n/2)` points, for large `n`. -/
theorem ball_card : ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∀ y' : Input n,
    (Finset.univ.filter (fun y : Input n => hamming y y' ≤ 1 / 16)).card ≤ 2 ^ (n / 2) := by sorry

end IPPComplexities.Unconditional.Diag
