-- Prove2me | Theorems.hex_b5.hex_b8.Thm_RamseyLB_clique_mono_superpoly
-- name    : RamseyLB.clique_mono_superpoly
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T23:25:47.401899+00:00
-- url     : https://prove2.me/theorems/b5b873d5-cecf-5bae-8e65-319a61b68c74
-- title:
--   Super-polynomial monotone lower bound for $\lfloor\sqrt{\sqrt n}\rfloor$-clique (corollary)
-- statement:
--   ## Milestone 4 — Super-polynomial monotone lower bound for clique (corollary)
--
--   **Statement.** For every polynomial degree $c$ there is an $N$ such that for
--   $n \ge N$, no monotone circuit of size at most $n^c$ computes
--   `RamseyLB.CliqueFun (⌊√√n⌋) n`: with the clique size $k = \lfloor n^{1/4}\rfloor$
--   growing with the graph, the $k$-clique function has **no** polynomial-size
--   monotone circuit family.
--
--   Verbatim (Alon–Boppana 1987, on the flagship consequence of the method):
--   *"detecting cliques of size $(1/4)(m/\log m)^{2/3}$ ... requires monotone
--   circuits $\exp(\Omega((m/\log m)^{1/3}))$"* — in the qualitative reading used
--   here: super-polynomial, i.e. beyond every fixed polynomial degree.
--
--   Modeling: derived from Milestone 3 by taking $k = \lfloor\sqrt{\sqrt n}\rfloor$
--   (so $3 \le k \le n^{1/4}$ for large $n$): the bound $n^{c_0 k} = n^{c_0\lfloor\sqrt{\sqrt n}\rfloor}$
--   eventually dominates $n^c$. This is the precise sense in which Ramsey-type
--   extremal constructions (sunflowers + Ramsey graphs) "establish lower bounds for
--   computational problems" — they beat every polynomial in the monotone model, and
--   the goal theorem asks whether the same can be done in the general model.
-- source:
--   Corollary of Razborov (1985) / Alon–Boppana (1987): with $k = \lfloor n^{1/4}\rfloor$-scale parameters the monotone bound $n^{\Omega(k)}$ is super-polynomial

import Definitions.hex_24.hex_08.Def_ramsey_lb_core

namespace RamseyLB

open NaturalProofs

/-- **Super-polynomial monotone lower bound for clique (corollary).** For every
polynomial degree `c`, no monotone circuit of size at most `n ^ c` decides
whether an `n`-vertex graph contains a clique on `⌊√√n⌋` vertices, once `n` is
large enough: Ramsey/sunflower-based constructions beat every polynomial in the
monotone world. -/
theorem clique_mono_superpoly (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (C : Circuit (Fin n × Fin n)), IsMonoCircuit C →
      (∀ x : Graph n, C.eval x = CliqueFun (Nat.sqrt (Nat.sqrt n)) n x) →
        n ^ c < C.size := by
  sorry

end RamseyLB
