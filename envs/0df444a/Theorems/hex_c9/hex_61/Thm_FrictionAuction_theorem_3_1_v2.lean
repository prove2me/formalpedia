-- Prove2me | Theorems.hex_c9.hex_61.Thm_FrictionAuction_theorem_3_1_v2
-- name    : FrictionAuction.theorem_3_1_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:00:58.80482+00:00
-- url     : https://prove2.me/theorems/c9618efc-3e05-5fe5-b4f8-469c799cebce
-- title:
--   Theorem 3.1 — Algorithm 1 terminates finitely (corrected: separable payment functions, Assumption 4.1, with the direction of Proposition 4.2)
-- statement:
--   Assume the payment functions are separable (Assumption 4.1): there are $\alpha\in\mathbb R^N_{++}$ and $\beta\in\mathbb R^M_{++}$ with $q'_{ij}(p_j)=\alpha_i\beta_j$ for all $i$, $j$ and $p_j\ge0$. Then Algorithm 1, run with the direction of Proposition 4.2 ($d^*_j=1/\beta_j$ for $j\in X^*$ and $d^*_j=0$ otherwise), terminates in a finite number of iterations: there exist $T$ and a run $P_0=0,\dots,P_T$ of Algorithm 1 whose direction at every price $P_t$ ($t<T$) is that direction for the minimal maximally over-demanded set $X^*(P_t)$, every step size finite, ending with $X^*(P_T)=\emptyset$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: Algorithm 1: Line 4 increases p along d* until event (a) or (b), with step size c̄(p, d*) → IsIteration: (LSC) of the direction, supp⁺(d) ≠ ∅, step c̄ the least upper bound (IsLUB, a real number) of {λ ≥ 0 : supp⁺(d) is the minimal maximizer of O(·; p + λ'd) for all λ' ∈ [0, λ)}; a run starts at P 0 = 0; reason: c̄ is the first point where event (a) or (b) occurs; IsLUB with a real c̄ makes every step finite, as the algorithm requires, and no sSup junk value can enter
--   encoding: Algorithm 1 terminates in a finite number of iterations → there is a complete run of finite length T in which every direction is the direction of Proposition 4.2 at the current price; reason: with this direction rule Algorithm 1 is deterministic (unique minimal maximizer X*, unique least upper bound c̄), so the existence of such a run is termination of the algorithm
--   correction: all payment functions, directions computed by Algorithm 2 → separable payment functions (Assumption 4.1, p. 14) and the direction of Proposition 4.2; reason: in the stated generality the algorithm need not terminate. For two unit-supply goods and five unit-demand buyers with linear payments, slopes $(\tfrac1{100},\tfrac1{100})$, $(\tfrac1{100},\tfrac1{100})$, $(1,1)$, $(\tfrac1{20},\tfrac1{10})$, $(1,4)$ and singleton values $(\tfrac1{100},0)$, $(0,\tfrac1{100})$, $(1,1)$, $(\tfrac1{20},\tfrac1{10})$, $(1,4)$, the set $X^*=\{1,2\}$ is the minimal maximizer exactly while $1\le(1-p_1)/(1-p_2)\le4$; Algorithm 2 returns the direction $(1,10)$ at ratio $1$ and $(20,\tfrac14)$ at ratio $4$; each step ends with event (b) on the opposite boundary, and every two steps multiply $1-p$ by $228/1027$, so the run never reaches the minimum equilibrium price $(1,1)$. The proof of Proposition 5.3, Case (iv) (p. 21), treats the minimal solution of (D2) as constant during an iteration; here it changes when the ratio passes $2$ without violating (LSC). In the separable case the direction depends only on $X^*$, event (b) does not occur (Observation 5.4, p. 22) and Proposition 5.1 bounds the number of iterations. Excluded: non-separable payment functions
--
--   **Formalization Note.** This statement supersedes `FrictionAuction.theorem_3_1`, which was stated for all payment functions with Algorithm 2's directions and was disproved on the instance above. It has not been proved.
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 3.1, p. 8

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Theorem 3.1** (Oki and Sato, arXiv:2604.10563v3, Theorem 3.1, p. 8), corrected to the
separable case. "Algorithm 1 terminates in a finite number of iterations."

Under Assumption 4.1 (`q'_ij(p_j) = α_i β_j`, p. 14), Algorithm 1 run from `p = 0` with the
direction of Proposition 4.2 (`d*_j = 1/β_j` on `X*`, `0` elsewhere) reaches `X* = ∅` after
finitely many iterations: there are `T` and a complete run `P 0 = 0, …, P T` whose direction at
every price `P t` is that direction for the minimal maximally over-demanded set `X*(P t)`, every
step size finite.

**Correction.** The source states the theorem for all payment functions, with the directions of
Algorithm 2. In that generality it fails: for two unit-supply goods and five unit-demand buyers
with linear payments of slopes `(1/100, 1/100)`, `(1/100, 1/100)`, `(1, 1)`, `(1/20, 1/10)`,
`(1, 4)` and singleton values `(1/100, 0)`, `(0, 1/100)`, `(1, 1)`, `(1/20, 1/10)`, `(1, 4)`, the
set `X* = {1, 2}` is the minimal maximizer while `1 ≤ (1 − p₁)/(1 − p₂) ≤ 4`, Algorithm 2 returns
`(1, 10)` at ratio `1` and `(20, 1/4)` at ratio `4`, and the run alternates between the two
boundaries for ever, each round multiplying `1 − p` by `228/1027`. The proof of Proposition 5.3,
Case (iv) (p. 21), takes the minimal solution of (D2) to be constant during an iteration, which
it is not here. For separable payment functions the direction depends only on `X*`
(Proposition 4.2), event (b) cannot occur (Observation 5.4, p. 22) and Proposition 5.1 bounds
the number of iterations.

**Formalization Note.** With this direction rule Algorithm 1 is deterministic (`X*(P t)` is
unique and the step `c̄` is a least upper bound), so the existence of a complete run is
termination of the algorithm. `IsIteration` also requires (LSC) of each direction
(Proposition 4.2 proves it). -/
theorem theorem_3_1_v2 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (α : N → ℝ) (β : M → ℝ) (hA : Assumption41 mk α β) :
    ∃ (T : ℕ) (P D : ℕ → M → ℝ), IsRun mk T P D ∧
      ∀ t < T, ∃ Xs : Finset M, IsMinMaxOverDemanded mk (P t) Xs ∧
        D t = fun j => if j ∈ Xs then 1 / β j else 0 := by sorry

end FrictionAuction
