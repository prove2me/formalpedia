-- Prove2me | Theorems.hex_81.hex_88.Thm_LaborFisherCE_theorem_3
-- name    : LaborFisherCE.theorem_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:38.673096+00:00
-- url     : https://prove2.me/theorems/81881946-34a3-583c-9d03-6533d559a8ec
-- title:
--   Theorem 3 — with all endowments equal, Algorithm 1 (λ = 1 − 0.09k⁻⁴) computes exact equilibrium prices with poly(m, n, k) arithmetic operations
-- statement:
--   There are constants $C,D$ such that the following holds. Take any linear labor market satisfying the standing assumptions and Assumption 1 with all endowments equal ($B_i=E_j$ for all $i,j$), and any threshold $\varepsilon>0$. Run Algorithm 1 with $\lambda=1-0.09k^{-4}$ on the market rescaled to $B_i=E_j=1$. Then there is an iteration count $N$ such that:
--   * every Step-1 test (or return) of every run with $\mathrm{iter}\ge N$ has competitive equilibrium prices of the given market;
--   * if $\varepsilon<1/k$, every returned price is a competitive equilibrium price;
--   * every state of every run with $\mathrm{iter}\le N$ has performed at most $C(1+n+m+k)^D$ arithmetic operations, independently of $v$, $c$ and the endowments;
--   * no run gets stuck before returning.
--
--   Differences from the source:
--   - encoding: Algorithm 1 with its nondeterministic choices ('there exists i, ℓ, ℓ′', ties in argmax) → the transition relation `Step M ε lam` from `AlgState.init M`; the claim holds for every reachable state (every run); reason: a nondeterministic algorithm is the set of its runs; each transition is one printed step
--   - reading: all endowments B_i's and E_j's are equal → B_i = E_j for all i, j (one common value); reason: the proof sets all B_i = E_j = 1 (PDF 15)
--   - reading: Algorithm 1 computes exact equilibrium prices (with all endowments equal) → Algorithm 1 is run on M.unitEndowments; the prices are equilibrium prices of M; reason: PDF 15: 'we can set all B_i = E_j = 1 … while preserving the set of equilibrium prices' (Theorem 10's scaling)
--   - reading: in strong polynomial time, with O(poly(m, n, k)) arithmetic operations → ∃ C D (before the instance), ∃ N: Step-1 tests with iter ≥ N have CE prices; ops ≤ C(1 + n + m + k)^D for iter ≤ N; no run gets stuck; for ε < 1/k returned prices are CE prices; reason: the existential polynomial is the paper's O(poly(·)); the iteration cap N makes 'computes' independent of the unspecified threshold ε. Excluded case: for ε ≥ 1/k a run may return early with non-equilibrium prices
--   - encoding: arithmetic operations → unit-cost exact real arithmetic, (n + m + 1)(k + 1)³ operations per transition; reason: any per-transition charge polynomial in (n, m, k) yields an equivalent existential bound
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 3, p. 15

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1

/-!
# Theorem 3 — with equal endowments Algorithm 1 is strongly polynomial

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 3, p. 15.

"When all endowments `B_i`'s and `E_j`'s are equal, by setting `λ = 1 − 0.09k⁻⁴`, Algorithm 1
computes a set of exact equilibrium prices in strong polynomial time, with `O(poly(m, n, k))`
arithmetic operations (independent of the bit-length of the input)."

**Formalization Note.**
* "All endowments equal": one common value, `B_i = E_j` for all `i, j` (p. 15: "we can set all
  `B_i = E_j = 1`"); with `Σ B = Σ E` this forces `n = m`.
* As in the paragraph before the theorem (p. 15), the algorithm is run on the rescaled market
  `M.unitEndowments` (`B_i = E_j = 1`, same `v`, `c`), whose equilibrium prices are those of
  `M` (Theorem 10's scaling); the conclusion is about equilibrium prices of the given market `M`.
* "Computes exact equilibrium prices with `O(poly(m, n, k))` operations": there are constants
  `C, D` (fixed before the instance) such that for every instance and threshold `ε > 0` there is
  an iteration count `N` with (ii) every Step-1 test (or return) of every run with `iter ≥ N` has
  equilibrium prices, and (ii') if `ε < 1/k` every returned price is an equilibrium price; (iii)
  every state of every run with `iter ≤ N` has `ops ≤ C (1 + n + m + k)^D` — independent of `v`, `c`
  and the endowments; (iv) no run gets stuck before returning. Unit-cost real arithmetic, as in
  `Def_LaborFisherCE_Algorithm1`.
* Hypotheses: standing assumptions and Assumption 1.
-/

namespace LaborFisherCE

/-- **Theorem 3** (arXiv:2606.15060v1, p. 15): when all `B_i` and `E_j` are equal, Algorithm 1
with `λ = 1 − 0.09 k⁻⁴` (run on the market rescaled to unit endowments) computes exact
equilibrium prices with a number of arithmetic operations bounded by a fixed polynomial in
`m, n, k`. -/
theorem theorem_3 :
    ∃ C D : ℕ, ∀ (n m k : ℕ) (M : LinearMarket n m k), M.Standing → M.Assumption1 →
      (∀ i j, M.B i = M.E j) → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ s : AlgState n m k, Reachable M.unitEndowments ε (lamStar k) s →
          (((s.phase = Phase.check ∨ s.phase = Phase.done) ∧ N ≤ s.iter) → M.IsCEPrice s.p) ∧
          ((s.phase = Phase.done ∧ ε < 1 / (k : ℝ)) → M.IsCEPrice s.p) ∧
          (s.iter ≤ N → s.ops ≤ C * (1 + n + m + k) ^ D) ∧
          (s.phase ≠ Phase.done → ∃ s', Step M.unitEndowments ε (lamStar k) s s') := by sorry

end LaborFisherCE
