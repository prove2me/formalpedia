-- Prove2me | Theorems.hex_91.hex_4c.Thm_ChanTomoPT_theorem_1_2
-- name    : ChanTomoPT.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:59:02.351005+00:00
-- url     : https://prove2.me/theorems/914c2b28-5244-53aa-8e4c-b4d00b250fa1
-- title:
--   Theorem 1.2 (corrected: d2 ≥ 2 at τ = 1, r ≤ d1d2 in the lower bounds) — Heisenberg-to-classical phase transition of channel tomography
-- statement:
--   Let $\mathcal E$ be an unknown quantum channel with input dimension $d_1$, output dimension $d_2$ and Kraus rank at most $r$, and $\tau=rd_2/d_1\ge1$. The query complexity of tomography of $\mathcal E$ to error $\varepsilon$ (success probability at least $2/3$ for every channel of the class) satisfies:
--
--   1. (boundary upper bounds) there is $C>0$ such that for all $d_1,d_2,r$ with $rd_2=d_1$ and $\varepsilon\in(0,1)$, some parallel tester with at most $C\,rd_1d_2/\varepsilon$ queries learns $\mathbf{QChan}^r_{d_1,d_2}$ in Choi trace norm, and some parallel tester with at most $C\min\{rd_1^{1.5}d_2/\varepsilon,\,rd_1d_2/\varepsilon^2\}$ queries learns it in diamond norm (estimates in $\mathbf{QChan}^r_{d_1,d_2}$);
--   2. (classical upper bound) there is $C>0$ such that for all $d_1\le rd_2$ and $\varepsilon\in(0,1)$, some parallel tester with at most $C\,rd_1d_2/\varepsilon^2$ queries learns the class in diamond norm, and one in Choi trace norm;
--   3. (boundary lower bound) there are $c,\varepsilon_0,N_0>0$ such that for $d_2\ge2$, $rd_2=d_1$, $rd_1d_2\ge N_0$ and $\varepsilon\in(0,\varepsilon_0]$, every sequential tester learning the class in Choi trace norm or in diamond norm uses at least $c\,rd_1d_2/\varepsilon$ queries;
--   4. (away-from-boundary lower bound) for every $c\in(0,1]$ there are $c',\varepsilon_0,N_0>0$ such that for $(1+c)d_1\le rd_2$, $r\le d_1d_2$, $rd_1d_2\ge N_0$ and $\varepsilon\in(0,\varepsilon_0]$, every sequential tester learning the class in either norm uses at least $c'\,rd_1d_2/\varepsilon^2$ queries.
--
--   Differences from the source:
--   - correction: boundary regime lower bound Ω(r d1 d2/ε) for all d2 → d2 ≥ 2 in the boundary lower bound; reason: for d2 = 1, r = d1 the class is the single channel ρ ↦ tr ρ and 0 queries suffice (r d1 d2 = d1² is unbounded); Theorem 6.1 needs d2 ≥ 2 (see its correction)
--   - correction: away-from-boundary lower bound Ω(r d1 d2/ε²) for all r → r ≤ d1 d2 in the away-from-boundary lower bound; reason: the Kraus rank never exceeds d1 d2 (p. 14); for r > d1 d2 the class stops growing while r d1 d2/ε² grows. For d1d2/2 < r ≤ d1d2 the bound follows from Theorem 6.2 at r′ = ⌊d1d2/2⌋ (remark under (55)) with adjusted constants
--   - reading: Θ, O, Ω → existential constants chosen before d1, d2, r, ε; lower bounds with thresholds ε ≤ ε0 and r d1 d2 ≥ N0; away-from-boundary constants depend only on c; reason: standard reading; Theorems 6.1-6.2 supply explicit thresholds
--   - reading: range of ε not stated → ε ∈ (0, 1); reason: the range of Lemma 8.1 / the cited tomography algorithms the proof uses
--   - reading: an estimate F → estimates are channels in QChan^r_{d1,d2}; reason: the proof outputs Contract_r(W), a channel of Kraus rank ≤ r (estimation task A_E ⊆ QChan^r)
--   - generalization: classical upper bound O(r d1 d2/ε²) in the regime τ ≥ 1 + c → stated for every τ ≥ 1 (d1 ≤ r d2); reason: Theorem 3.4 has no τ condition; the regime τ ≥ 1 + c is a special case
--   - encoding: a parallel tester producing an estimate → ParTomography: some parallel tester (Definition 2.10, arbitrary outcome type) whose outcomes are labelled by estimates; reason: Lean encoding of "an algorithm making parallel queries"
--   - encoding: tomography algorithm using n queries → SeqTomography: any sequential tester (Definition 2.11, arbitrary outcome type) with arbitrary linear maps as estimates; reason: covers every adaptive coherent algorithm, as the page does
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 1.2, p. 4

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 1.2** (boundary and away-from-boundary regimes; corrected: `d2 ≥ 2` at `τ = 1`,
`r ≤ d1 d2` in the lower bounds; arXiv:2604.17369v2, Theorem 1.2, pp. 4–5). For an unknown channel
`E` with input dimension `d1`, output dimension `d2`, Kraus rank at most `r`, and dilation rate
`τ = r d2 / d1 ≥ 1`, the query complexity of tomography of `E` to within error `ε` satisfies:
* boundary regime `τ = 1`: `Θ(r d1 d2 / ε)` for Choi trace norm error; an upper bound
  `O(min{r d1^{1.5} d2 / ε, r d1 d2 / ε²})` and a lower bound `Ω(r d1 d2 / ε)` for diamond norm
  error;
* away-from-boundary regime `τ ≥ 1 + c`, `c ∈ (0, 1]` fixed: `Θ(r d1 d2 / ε²)` for both norms.

Formal reading (four clauses). Upper bounds are parallel testers (Definition 2.10) whose estimates
are channels in `QChan^r_{d1,d2}`, for `ε ∈ (0, 1)`, with one absolute constant `C` per clause;
the classical-scaling upper bound is stated for every `τ ≥ 1` (it contains `τ ≥ 1 + c`). Lower
bounds hold for every sequential tester (Definition 2.11: adaptive, coherent, arbitrary outcome
type and estimates) learning the class in either norm, with constants and thresholds `ε ≤ ε₀`,
`r d1 d2 ≥ N₀` chosen before `d1, d2, r, ε` (absolute at `τ = 1`, depending only on `c` away from
it). Corrections: `d2 ≥ 2` in the boundary lower bound and `r ≤ d1 d2` in the away-from-boundary
lower bound. -/
theorem theorem_1_2 :
    (∃ C : ℝ, 0 < C ∧ ∀ d1 d2 r : ℕ, 0 < d1 → 0 < d2 → 0 < r → r * d2 = d1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∃ n : ℕ, (n : ℝ) ≤ C * r * d1 * d2 / ε ∧
          ParTomography (QChan r d1 d2) (· ∈ QChan r d1 d2) (fun F E => choiDist F E) ε n) ∧
        (∃ n : ℕ, (n : ℝ) ≤ C * min (r * (d1 : ℝ) ^ (3 / 2 : ℝ) * d2 / ε) (r * d1 * d2 / ε ^ 2) ∧
          ParTomography (QChan r d1 d2) (· ∈ QChan r d1 d2) (fun F E => diamondDist F E) ε n)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ d1 d2 r : ℕ, 0 < d1 → 0 < d2 → 0 < r → d1 ≤ r * d2 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ n : ℕ, (n : ℝ) ≤ C * r * d1 * d2 / ε ^ 2 ∧
          ParTomography (QChan r d1 d2) (· ∈ QChan r d1 d2) (fun F E => diamondDist F E) ε n ∧
          ParTomography (QChan r d1 d2) (· ∈ QChan r d1 d2) (fun F E => choiDist F E) ε n) ∧
    (∃ c ε0 N0 : ℝ, 0 < c ∧ 0 < ε0 ∧ 0 < N0 ∧
      ∀ d1 d2 r : ℕ, 2 ≤ d2 → r * d2 = d1 → N0 ≤ (r : ℝ) * d1 * d2 →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∀ n : ℕ,
          (SeqTomography (QChan r d1 d2) (fun F E => choiDist F E) ε n ∨ SeqTomography (QChan r d1 d2) (fun F E => diamondDist F E) ε n) →
            c * r * d1 * d2 / ε ≤ n) ∧
    (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ c' ε0 N0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ 0 < N0 ∧
      ∀ d1 d2 r : ℕ, (1 + c) * d1 ≤ ((r * d2 : ℕ) : ℝ) → r ≤ d1 * d2 → N0 ≤ (r : ℝ) * d1 * d2 →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∀ n : ℕ,
          (SeqTomography (QChan r d1 d2) (fun F E => choiDist F E) ε n ∨ SeqTomography (QChan r d1 d2) (fun F E => diamondDist F E) ε n) →
            c' * r * d1 * d2 / ε ^ 2 ≤ n) := by sorry

end ChanTomoPT
