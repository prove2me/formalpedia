-- Prove2me | Theorems.hex_a0.hex_68.Thm_StabExtentRank_lemma_5_5
-- name    : StabExtentRank.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:34.414304+00:00
-- url     : https://prove2.me/theorems/a0688cfb-ff6e-5333-9a32-f4259dfdc819
-- title:
--   Lemma 5.5 — logarithmic inversion
-- statement:
--   For $k,L\ge1$,
--   $$L^2=O\big(k\log(1+k)\big)\ \Longrightarrow\ k=\Omega\Big(\frac{L^2}{\log(1+L)}\Big):$$
--   for every constant $C>0$ there is $c>0$, depending only on $C$, such that all reals $k,L\ge1$ with $L^2\le Ck\log_2(1+k)$ satisfy $k\ge cL^2/\log_2(1+L)$.
--
--   This inverts the bound functions $S$ and $B$ in the lower-bound corollaries.
--
--   Differences from the source:
--   - reading: L² = O(k log(1+k)) ⟹ k = Ω(L²/log(1+L)) for k, L ≥ 1 → ∀ C > 0 ∃ c > 0 ∀ real k, L ≥ 1: L² ≤ C k log₂(1+k) → c L²/log₂(1+L) ≤ k; reason: the meaning of the asymptotic notation, with logarithms to base two (Section 2 conventions)
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 5.5, p. 19

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 5.5 (Logarithmic inversion; arXiv:2610.06819v1, p. 19). For `k, L ≥ 1`,
`L² = O(k log(1 + k))` implies `k = Ω(L² / log(1 + L))`: for every constant `C > 0` there is
`c > 0` (depending only on `C`) such that every pair of reals `k, L ≥ 1` with
`L² ≤ C k log₂(1 + k)` satisfies `k ≥ c L² / log₂(1 + L)`. -/
theorem lemma_5_5 :
    ∀ C : ℝ, 0 < C → ∃ c : ℝ, 0 < c ∧ ∀ k L : ℝ, 1 ≤ k → 1 ≤ L →
      L ^ 2 ≤ C * k * Real.logb 2 (1 + k) → c * L ^ 2 / Real.logb 2 (1 + L) ≤ k := by sorry

end StabExtentRank
