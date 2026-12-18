-- Prove2me | Theorems.hex_7b.hex_9a.Thm_FrictionAuction_theorem_3_2
-- name    : FrictionAuction.theorem_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:06.230614+00:00
-- url     : https://prove2.me/theorems/7b9ae885-c29f-58c6-93fe-dee16a9d62cb
-- title:
--   Theorem 3.2 — the output of Algorithm 1 is the minimum equilibrium price vector
-- statement:
--   For every market satisfying the standing assumptions and every run of Algorithm 1 — starting from $p=0$, moving at each iteration along a direction $d$ that satisfies (LSC) with step size the first occurrence of event (a) or (b), and stopping when $X^*(p)=\emptyset$ — the output $p^*=P_T$ is an equilibrium price vector and $p^*\le p'$ for every equilibrium price vector $p'$; that is, $p^*$ is the minimum equilibrium price vector.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: Algorithm 1: Line 4 increases p along d* until event (a) or (b), with step size c̄(p, d*) → IsIteration: (LSC) of the direction, supp⁺(d) ≠ ∅, step c̄ the least upper bound (IsLUB, a real number) of {λ ≥ 0 : supp⁺(d) is the minimal maximizer of O(·; p + λ'd) for all λ' ∈ [0, λ)}; a run starts at P 0 = 0; reason: c̄ is the first point where event (a) or (b) occurs; IsLUB with a real c̄ makes every step finite, as the algorithm requires, and no sSup junk value can enter
--   - generalization: runs of Algorithm 1, whose Line 2 takes d* from Algorithm 2 → every run whose directions satisfy (LSC) at each iteration; reason: the paper's proof uses only (LSC) (p. 13: 'our argument relies solely on (LSC)'); Algorithm 2's directions satisfy (LSC) by Theorem 4.4, so the paper's statement is the special case
--   - encoding: p* coincides with the minimum equilibrium price vector → p* is an equilibrium price vector and p* ≤ p' for every equilibrium price vector p'; reason: same meaning, without presupposing that a minimum exists (the paper cites Schlegel [44] for existence)
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 3.2, p. 8

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1

namespace FrictionAuction

/-- **Theorem 3.2** (Oki and Sato, arXiv:2604.10563v3, Theorem 3.2, p. 8). The output `p*` of
Algorithm 1 coincides with the minimum equilibrium price vector.

For every market satisfying the standing assumptions of Section 2.1 and every complete run of
Algorithm 1 (from `p = 0`, with directions satisfying (LSC) at every iteration, step sizes `c̄` the
first occurrence of event (a) or (b), stopping when `X*(p) = ∅`), the output `p* = P T` is an
equilibrium price vector and `p* ≤ p'` for every equilibrium price vector `p'`.

**Formalization Note.** The directions are arbitrary (LSC) directions: the paper's proof "relies
solely on (LSC)" (p. 13). The conclusion "p* is the minimum equilibrium price vector" is stated as
"equilibrium and below every equilibrium", which does not presuppose that a minimum exists
(the paper cites Schlegel [44] for existence). -/
theorem theorem_3_2 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (T : ℕ) (P D : ℕ → M → ℝ) (hrun : IsRun mk T P D) :
    IsEquilibriumPrice mk (P T) ∧ ∀ p' : M → ℝ, IsEquilibriumPrice mk p' → P T ≤ p' := by sorry

end FrictionAuction
