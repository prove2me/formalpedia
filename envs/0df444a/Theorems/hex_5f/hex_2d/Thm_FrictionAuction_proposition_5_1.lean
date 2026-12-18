-- Prove2me | Theorems.hex_5f.hex_2d.Thm_FrictionAuction_proposition_5_1
-- name    : FrictionAuction.proposition_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:48.456631+00:00
-- url     : https://prove2.me/theorems/5f2da085-bb87-5f04-b311-5a8b9f108c6c
-- title:
--   Proposition 5.1 — event (a) occurs at most s(M)(m+1)n times
-- statement:
--   In every (partial) run of Algorithm 1, the number of iterations that end with event (a) is at most $s(M)\,(m+1)\,n$, where $m=|M|$ and $n=|N|$; in particular event (a) occurs $O(s(M)mn)$ times.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: Algorithm 1: Line 4 increases p along d* until event (a) or (b), with step size c̄(p, d*) → IsIteration: (LSC) of the direction, supp⁺(d) ≠ ∅, step c̄ the least upper bound (IsLUB, a real number) of {λ ≥ 0 : supp⁺(d) is the minimal maximizer of O(·; p + λ'd) for all λ' ∈ [0, λ)}; a run starts at P 0 = 0; reason: c̄ is the first point where event (a) or (b) occurs; IsLUB with a real c̄ makes every step finite, as the algorithm requires, and no sSup junk value can enter
--   - generalization: runs of Algorithm 1, whose Line 2 takes d* from Algorithm 2 → every run whose directions satisfy (LSC) at each iteration; reason: the paper's proof uses only (LSC) (p. 13: 'our argument relies solely on (LSC)'); Algorithm 2's directions satisfy (LSC) by Theorem 4.4, so the paper's statement is the special case
--   - generalization: event (a) occurs at most O(s(M)mn) times → at most s(M)(m + 1)n iterations t < T end with event (a), for every partial run; reason: the explicit bound is the one the proof derives (θ_t strictly decreases from θ₀ ≤ s(M)(m + 1)n, p. 20); it implies the O(·) statement, and partial runs include every execution
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition 5.1, p. 20

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1

namespace FrictionAuction

open Classical in
/-- **Proposition 5.1** (Oki and Sato, arXiv:2604.10563v3, Proposition 5.1, p. 20). Event (a) in
Line 4 of Algorithm 1 occurs at most `O(s(M) m n)` times; the proof (p. 20) gives the explicit
bound `θ₀ ≤ s(M)(m + 1)n`.

For every (partial) run of Algorithm 1 with (LSC) directions, the number of iterations `t < T`
that end with event (a) is at most `s(M) (m + 1) n`, where `m = |M|`, `n = |N|`.

**Formalization Note.** The `O(·)` is replaced by the explicit bound of the proof
(`θ_t = (m+1) O(X*_t; p^{(t)}) − |X*_t|` strictly decreases from `θ₀ ≤ s(M)(m + 1)n`, p. 20).
Partial runs cover every execution, finished or not. -/
theorem proposition_5_1 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (T : ℕ) (P D : ℕ → M → ℝ) (hrun : IsPartialRun mk T P D) :
    (((Finset.range T).filter (fun t => EndsWithEventA mk P D t)).card : ℤ) ≤
      (∑ j, mk.s j) * ((Fintype.card M : ℤ) + 1) * (Fintype.card N : ℤ) := by sorry

end FrictionAuction
