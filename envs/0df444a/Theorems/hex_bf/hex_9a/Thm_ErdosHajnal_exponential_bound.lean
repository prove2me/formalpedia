-- Prove2me | Theorems.hex_bf.hex_9a.Thm_ErdosHajnal_exponential_bound
-- name    : ErdosHajnal.exponential_bound
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T20:29:49.393674+00:00
-- url     : https://prove2.me/theorems/bf9ad759-ad9a-5461-a7d6-adc0d0f6f166
-- title:
--   The Erdős–Hajnal exponential bound
-- statement:
--   For every finite graph $H$ there is a constant $c>0$ such that every non-null finite graph $G$ with no induced copy of $H$ satisfies
--
--   $$\kappa(G)\ \ge\ 2^{c\sqrt{\log |G|}},$$
--
--   where $\kappa(G)$ is the number of vertices in a largest clique or independent set and $\log$ is the base-$2$ logarithm. Non-null means $|G|\ge 1$. This is Theorem 1.2 of Bucić–Nguyen–Scott–Seymour, recording the 1989 theorem of Erdős and Hajnal.
-- source:
--   M. Bucić, T. Nguyen, A. Scott, and P. Seymour, Induced subgraph density. I. A loglog step towards Erdős–Hajnal, https://arxiv.org/abs/2301.10147, Theorem 1.2, which records P. Erdős and A. Hajnal, Ramsey-type theorems, Discrete Appl. Math. 25 (1989), 37–52, https://doi.org/10.1016/0166-218X(89)90045-0. The paper states that all logarithms are base 2, and that the bound holds for every non-null H-free graph.

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem exponential_bound {W : Type} [Fintype W] (H : SimpleGraph W) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        0 < Fintype.card V → ¬ H ⊴ G →
          ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
            (s.card : ℝ) ≥ (2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (Fintype.card V : ℝ))) := by
  sorry

end ErdosHajnal
