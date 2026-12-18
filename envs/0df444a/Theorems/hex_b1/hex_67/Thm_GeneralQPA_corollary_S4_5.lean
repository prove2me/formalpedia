-- Prove2me | Theorems.hex_b1.hex_67.Thm_GeneralQPA_corollary_S4_5
-- name    : GeneralQPA.corollary_S4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:56.507686+00:00
-- url     : https://prove2.me/theorems/b167cb8b-4d1e-56a2-91de-c1c583ea240a
-- title:
--   Corollary S4.5 — a spectrum ordering induces a unique path graph
-- statement:
--   Let $q=(q_1,\dots,q_d)$ have distinct entries. There is a unique path graph $\gamma$ whose top-level vertices are ordered by decreasing $q$, i.e. $(\gamma_{a,d})_1<(\gamma_{b,d})_1\iff q_a>q_b$; for this path graph every edge $\langle a,b\rangle$ is of type $\backslash$ if $q_a>q_b$ and of type $/$ if $q_a<q_b$.
--
--   With this path graph the Weyl weight of a tableau factorizes into edge ratios $r_{a,b}<1$, which yields the geometric approximation of Theorem S4.6.
--
--   Differences from the source:
--   - encoding: path graphs as sets of disjoint paths → row functions γ(a, b) as in Lemma S4.4; reason: the same objects
--   - encoding: d ≥ 1 implicit → hypothesis 1 ≤ d; reason: the top level must exist
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S4.5, p. 19 (PDF 35)

import Mathlib
import Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S4.5 (Path-graphs induced by spectrum ordering), PDF 35. For a spectrum `q` with
distinct entries there is a unique path graph with `(γ_{a,d})_1 < (γ_{b,d})_1 ⇔ q_a > q_b`
(Eq. (S95)); for it, every edge `⟨a, b⟩` is of type `\` iff `q_a > q_b` and of type `/` iff
`q_a < q_b` (Eq. (S96)). -/
theorem corollary_S4_5 {d : ℕ} (hd : 1 ≤ d) (q : Fin d → ℝ) (hq : Function.Injective q) :
    (∃! γ : Fin d → Fin d → ℕ, IsPathGraphOf q γ) ∧
      ∀ γ, IsPathGraphOf q γ → ∀ e : Edge d, (IsBackslash γ e ↔ q e.1.2 < q e.1.1) := by sorry

end GeneralQPA
