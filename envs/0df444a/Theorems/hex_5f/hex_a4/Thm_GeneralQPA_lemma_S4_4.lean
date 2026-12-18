-- Prove2me | Theorems.hex_5f.hex_a4.Thm_GeneralQPA_lemma_S4_4
-- name    : GeneralQPA.lemma_S4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:06.468191+00:00
-- url     : https://prove2.me/theorems/5fa4af37-79ff-5557-ab97-3f09e4783431
-- title:
--   Lemma S4.4 — each permutation determines a unique path graph
-- statement:
--   A path graph is a family of $d$ disjoint directed paths $\gamma_a$ in the Gelfand–Tsetlin lattice $V=\{(i,j):1\le i\le j\le d\}$, path $a$ running from level $a$ to level $d$ by steps of type $\backslash$ ($(i,j)\to(i,j+1)$) or $/$ ($(i,j)\to(i+1,j+1)$). For every permutation $\pi\in S_d$ there is a unique path graph whose top vertices are $\gamma_{a,d}=(\pi^{-1}(a),d)$; equivalently (among path graphs), every edge $\langle a,b\rangle$ (the step of path $a$ into level $b$) is of type $\backslash$ if $\pi^{-1}(a)<\pi^{-1}(b)$ and of type $/$ if $\pi^{-1}(a)>\pi^{-1}(b)$.
--
--   Path graphs give the edge-variable parametrization of Gelfand–Tsetlin patterns used in the asymptotic analysis.
--
--   **Formalization Note** A path graph is encoded by the row $\gamma(a,b)$ of path $a$ at level $b$ (0-based); disjointness is injectivity at each level.
--
--   Differences from the source:
--   - encoding: path graphs as sets of disjoint paths → functions γ(a, b) = row of path a at level b, with steps of size 0 or 1 and distinct rows at each level; reason: the same objects
--   - encoding: d ≥ 1 implicit → hypothesis 1 ≤ d; reason: the top level must exist
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.4, p. 18 (PDF 34)

import Mathlib
import Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.4 (Path-graphs of permutations), PDF 34. For `π ∈ S_d` there is a unique path graph
whose top-level vertices are `γ_{a,d} = (π^{−1}(a), d)`; equivalently (for a path graph), whose
edges `⟨a, b⟩` are of type `\` iff `π^{−1}(a) < π^{−1}(b)` and of type `/` iff
`π^{−1}(a) > π^{−1}(b)` (Eq. (S88)). -/
theorem lemma_S4_4 {d : ℕ} (hd : 1 ≤ d) (π : Equiv.Perm (Fin d)) :
    (∃! γ : Fin d → Fin d → ℕ,
        IsPathGraph γ ∧ ∀ a : Fin d, γ a ⟨d - 1, by omega⟩ = (π.symm a).val) ∧
      ∀ γ : Fin d → Fin d → ℕ, IsPathGraph γ →
        ((∀ a : Fin d, γ a ⟨d - 1, by omega⟩ = (π.symm a).val) ↔
          ∀ e : Edge d, (IsBackslash γ e ↔ π.symm e.1.1 < π.symm e.1.2)) := by sorry

end GeneralQPA
