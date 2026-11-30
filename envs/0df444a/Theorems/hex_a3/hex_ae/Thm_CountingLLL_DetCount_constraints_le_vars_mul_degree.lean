-- Prove2me | Theorems.hex_a3.hex_ae.Thm_CountingLLL_DetCount_constraints_le_vars_mul_degree
-- name    : CountingLLL.DetCount.constraints_le_vars_mul_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:22:48.055895+00:00
-- url     : https://prove2.me/theorems/a3ae4d09-1c34-406e-b29e-1b3428d73818
-- title:
--   $m \le n(D+1)$ for CSP formulas
-- statement:
--   Let $\Phi$ be a CSP formula with $n$ variables and $m$ constraints, where every constraint $c$ has a nonempty scope $\mathrm{vbl}(c)$. Let $D$ be the maximum degree of its dependency graph: each constraint shares a variable with at most $D$ other constraints. Then
--
--   $$
--   m \le n\,(D+1).
--   $$
--
--   This counting fact is used in the proof of Theorem 1.2 to express the running-time bound, which a priori depends on $m$, in terms of $n$ and $D$ alone: $L = O(\log(m/\varepsilon)) = O(\log(nD/\varepsilon))$.
--
--   **Formalization Note** $D$ is `Φ.Dmax`, the maximum over all constraints of the number of other constraints whose scope meets its scope (in the full family).
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4.2 (Proof of Theorem 1.2), last paragraph: "using L = O(log(m/ε)) and m ≤ n(D+1)"

import Definitions.hex_09.hex_97.Def_CountingLLL_DetCount_CSP

set_option autoImplicit false

namespace CountingLLL.DetCount

theorem constraints_le_vars_mul_degree (Φ : CSP) : Φ.m ≤ Φ.n * (Φ.Dmax + 1) := by sorry

end CountingLLL.DetCount
