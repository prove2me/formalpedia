-- Prove2me | Theorems.hex_7b.hex_cf.Thm_LinTimeQEC_theorem_3
-- name    : LinTimeQEC.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:58.015472+00:00
-- url     : https://prove2.me/theorems/7bcfde7e-0e51-5d0d-b20b-6162d7463a73
-- title:
--   Theorem 3 (p. 32): random lossless Z-graphs with εi = (1+δ)/Δi exist for all large n (corrected: CΔ1 and n/C integral)
-- statement:
--   Fix $0<\delta<1$, integers $\Delta_1,\Delta_2>0$ and $C>0$ such that $C\Delta_1$ is an integer. There are $\eta_1,\eta_2>0$ and $N_0$ such that for all $n\ge N_0$ and every positive integer $m$ with $n/m=C$, there is an $(n,m,\Delta_1,\Delta_2,\eta_1,\eta_2,\varepsilon_1,\varepsilon_2)$ lossless Z-graph with $\varepsilon_i=(1+\delta)/\Delta_i$ for $i=1,2$.
--
--   Differences from the source:
--   - correction: any real C > 0, and an (n, m, …) lossless Z-graph with n/m = C "for all n large enough" → C with CΔ1 ∈ ℕ, and n ranging over those n ≥ N0 for which m = n/C is a positive integer; reason: Definition 6.1 requires (L1, R2) to be (Δ1, Δ′1)-biregular with Δ′1 = (n/m)Δ1 = CΔ1, a vertex degree, hence an integer; and m must be an integer. Counterexample to the printed statement: C = 1/2, Δ1 = 1 (each R2 vertex would need 1/2 neighbours in L1), so no graph exists for any n. Excluded cases: C with CΔ1 ∉ ℕ, and n with n/C ∉ ℕ (m undefined). See DISPROOF.md
--   - encoding: a bipartite graph → a simple graph given by 0/1 adjacency of its three blocks (no L1-R1 edges); reason: Definition 6.1 speaks of a graph; the configuration-model proof yields multigraphs, which concerns the proof, not the statement
-- source:
--   arXiv:2603.04543v2, Theorem 3, p. 32

import Mathlib
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph

set_option autoImplicit false

namespace LinTimeQEC

/-- **Theorem 3** (arXiv:2603.04543v2, p. 32; corrected: integrality of `CΔ1` and `n/C`). Fix
`0 < δ < 1`, integers `Δ1, Δ2 > 0` and `C > 0` with `CΔ1` an integer. Then there exist
`η1, η2 > 0` such that, for all `n` large enough and `m` a positive integer with `n/m = C`,
there exists an `(n, m, Δ1, Δ2, η1, η2, ε1, ε2)` lossless Z-graph with `εi = (1 + δ)/Δi`. -/
theorem theorem_3 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1)
    (hΔ2 : 0 < Δ2) (C : ℝ) (hC : 0 < C) (hCΔ : ∃ d : ℕ, (d : ℝ) = C * Δ1) :
    ∃ η1 η2 : ℝ, 0 < η1 ∧ 0 < η2 ∧ ∃ N0 : ℕ, ∀ n m : ℕ, N0 ≤ n → 0 < m → (n : ℝ) = C * m →
      Nonempty (LosslessZGraph n m Δ1 Δ2 η1 η2 ((1 + δ) / Δ1) ((1 + δ) / Δ2)) := by sorry

end LinTimeQEC
