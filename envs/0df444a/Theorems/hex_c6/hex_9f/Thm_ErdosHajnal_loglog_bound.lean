-- Prove2me | Theorems.hex_c6.hex_9f.Thm_ErdosHajnal_loglog_bound
-- name    : ErdosHajnal.loglog_bound
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T20:37:44.430138+00:00
-- url     : https://prove2.me/theorems/c69f495d-6ae0-527d-9c88-62a9de8815c8
-- title:
--   The log-log Erdős–Hajnal bound
-- statement:
--   For every finite graph $H$ there is a constant $c>0$ such that every finite graph $G$ with no induced copy of $H$ and with $|G|\ge 2$ satisfies
--
--   $$\kappa(G)\ \ge\ 2^{c\sqrt{\log |G|\cdot\log\log |G|}},$$
--
--   where $\kappa(G)$ is the number of vertices in a largest clique or independent set and $\log$ is the base-$2$ logarithm. This is Theorem 1.3 of Bucić–Nguyen–Scott–Seymour.
-- source:
--   M. Bucić, T. Nguyen, A. Scott, and P. Seymour, Induced subgraph density. I. A loglog step towards Erdős–Hajnal, https://arxiv.org/abs/2301.10147, Theorem 1.3. Logarithms are base 2, as stated in that paper. The hypothesis is $|G|\ge 2$.

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem loglog_bound {W : Type} [Fintype W] (H : SimpleGraph W) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        2 ≤ Fintype.card V → ¬ H ⊴ G →
          ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
            (s.card : ℝ) ≥
              (2 : ℝ) ^ (c * Real.sqrt
                (Real.logb 2 (Fintype.card V : ℝ) *
                  Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)))) := by
  sorry

end ErdosHajnal
