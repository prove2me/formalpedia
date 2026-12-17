-- Prove2me | Theorems.hex_5b.hex_23.Thm_MultidimBFM_theorem_3_1
-- name    : MultidimBFM.theorem_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:53.340604+00:00
-- url     : https://prove2.me/theorems/5b231864-a283-5781-b57c-6d8cfb843acd
-- title:
--   Theorem 3.1 — deterministic budget-feasible mechanisms have no bounded ratio w.r.t. OPT_Alg
-- statement:
--   For every $\alpha\ge1$ there are an instance (items, players), an additive valuation $v$ and a budget $B>0$ such that every deterministic budget-feasible mechanism (on the class of all additive cost functions) obtains value at most $\mathrm{OPT}_{Alg}(v,B,c)/\alpha$ on some additive cost profile $c$ with $\mathrm{OPT}_{Alg}(v,B,c)>0$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: additive cost functions (valid inputs, no no-overbidding) → the mechanism is budget feasible on C = all additive cost functions of each player (additiveCostClass); reason: the proof uses exactly these inputs
--   - reading: "M obtains value at most OPT_Alg(v, B, c)/α for some … c" → additionally 0 < OPT_Alg(v, B, c) at that c; reason: a ratio lower bound: with v ≡ 0 the printed sentence would hold for every mechanism; the proof’s bad inputs have positive optimum
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 3.1, p. 13, PDF 14

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-- **Theorem 3.1** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 3.1, p. 13, PDF 14). Consider any `α ≥ 1`. There is an
additive valuation `v` and budget `B` such that if `M` is a deterministic budget-feasible
mechanism, then `M` obtains value at most `OPT_Alg(v, B, c)/α` for some additive cost function `c`.

**Formalization Note.** The instance (items, players, `v`, `B > 0`) is existential; the
mechanism must be budget feasible on the class of all additive cost functions (no
no-overbidding). The bad input is required to have `OPT_Alg(c) > 0`, so the bound is a genuine
ratio (with `v ≡ 0` the printed sentence would hold trivially). -/
theorem theorem_3_1 :
    ∀ α : ℝ, 1 ≤ α → ∃ (n k : ℕ) (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ),
      IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
        ∀ M : DetMech n k, M.IsBF owner (additiveCostClass owner) B →
          ∃ c, InClass (additiveCostClass owner) c ∧ 0 < optAlg owner v B c ∧
            v (M.alloc c) ≤ optAlg owner v B c / α := by sorry

end MultidimBFM
