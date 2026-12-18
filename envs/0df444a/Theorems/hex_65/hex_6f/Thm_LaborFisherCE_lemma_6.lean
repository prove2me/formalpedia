-- Prove2me | Theorems.hex_65.hex_6f.Thm_LaborFisherCE_lemma_6
-- name    : LaborFisherCE.lemma_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:38.054063+00:00
-- url     : https://prove2.me/theorems/656fd9dd-da29-528a-b4a9-530c0c597cdf
-- title:
--   Lemma 6 — with threshold ε < 1/k the prices returned by Algorithm 1 are competitive equilibrium prices
-- statement:
--   Let the linear labor market satisfy the standing assumptions, Assumption 1 and Section 4's integrality of $B$ and $E$. Run Algorithm 1 with threshold $0<\varepsilon<1/k$ and any $\lambda\in(0,1)$. In every run that returns, the returned prices are competitive equilibrium prices.
--
--   Differences from the source:
--   - encoding: Algorithm 1 with its nondeterministic choices ('there exists i, ℓ, ℓ′', ties in argmax) → the transition relation `Step M ε lam` from `AlgState.init M`; the claim holds for every reachable state (every run); reason: a nondeterministic algorithm is the set of its runs; each transition is one printed step
--   - reading: λ unspecified in the lemma → any λ ∈ (0, 1); reason: p. 12: 'a lower bound of λ ∈ (0, 1) fraction'; the lemma fixes no value
--   - encoding: the output prices → s.p for every reachable state s with phase = done; reason: the returned state of a run
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: Section 4 standing assumption: budgets and earning requirements integral (p. 11), not repeated in the statement → hypothesis `M.IntegralEndowments`; reason: p. 11: 'Without loss of generality, we assume all budgets … and earning requirements … are integral'
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Lemma 6, p. 15

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1

/-!
# Lemma 6 — with threshold `ε < 1/k` the output prices of Algorithm 1 are equilibrium prices

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Lemma 6, p. 15 (proof p. 15).

**Formalization Note.**
* Algorithm 1 is the transition system `Step M ε lam`; "the output prices" are the prices of
  any reachable returned state (`phase = done`). The statement holds for every run.
* `λ` is any lower-bound parameter in `(0, 1)` (p. 12: "a lower bound of `λ ∈ (0, 1)`
  fraction"); Lemma 6 fixes no value. `0 < ε < 1/k`.
* Hypotheses: the standing assumptions, Assumption 1 and Section 4's integral budgets and
  earning requirements (p. 11), which the proof uses (integrality of the maximum flow).
* "Competitive equilibrium prices": `IsCEPrice` (some allocations complete them to a CE).
-/

namespace LaborFisherCE

/-- **Lemma 6** (arXiv:2606.15060v1, p. 15): when `ε < 1/k`, the prices returned by any run of
Algorithm 1 are competitive equilibrium prices. -/
theorem lemma_6 {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (hInt : M.IntegralEndowments) (ε lam : ℝ) (hε : 0 < ε) (hεk : ε < 1 / (k : ℝ))
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (s : AlgState n m k) (hs : Reachable M ε lam s)
    (hdone : s.phase = Phase.done) :
    M.IsCEPrice s.p := by sorry

end LaborFisherCE
