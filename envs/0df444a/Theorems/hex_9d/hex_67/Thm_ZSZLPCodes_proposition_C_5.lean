-- Prove2me | Theorems.hex_9d.hex_67.Thm_ZSZLPCodes_proposition_C_5
-- name    : ZSZLPCodes.proposition_C_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:57.250783+00:00
-- url     : https://prove2.me/theorems/9d67adb8-fb0d-5c96-b4b1-ea30fef1fd15
-- title:
--   Proposition C.5 — a simple Tanner cycle of length $2\,\mathrm{ord}(s)$ for every transition, and the girth bound (76)
-- statement:
--   Let $G$ be a finite group and $a,b\in\mathbb F_2[G]$ trinomials with distinct monomial terms, and let $T$ be the transition set (75). Then
--
--   1. for every $s\in T$, the Tanner graph of $H_{\mathrm{left}}=(L[a]\ L[b])$ contains a simple cycle of length $2\,\mathrm{ord}_G(s)$;
--   2. consequently $\mathrm{girth}(H_{\mathrm{left}})\le2\min_{s\in T}\mathrm{ord}_G(s)$, and
--   3. $2\min_{s\in T}\mathrm{ord}_G(s)\le2\max_{g\in G}\mathrm{ord}_G(g)$.
--
--   Differences from the source:
--   - encoding: girth (Definition C.4) and simple cycle → SimpleGraph.egirth of the Tanner graph; a closed walk with Walk.IsCycle; reason: Definition C.4's cycle-space minimum is the shortest cycle length
--   - encoding: trinomial with distinct monomial terms; min over T, max over G → wt = 3; ⨅ and ⨆ in ℕ∞; reason: T is nonempty for trinomials, so the infimum is attained
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Proposition C.5, p. 53

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_a3.hex_ec.Def_ZSZLPCodes_TannerGraph
import Definitions.hex_8d.hex_30.Def_ZSZLPCodes_TransitionSet

namespace ZSZLPCodes

/-- Proposition C.5 (arXiv:2607.27644v1, p. 53): for a finite group `G` and trinomials `a, b`
with distinct monomial terms, for every transition `s ∈ T` (75) the Tanner graph of
`H_left = (L[a] L[b])` contains a simple cycle of length `2 ord(s)`; consequently
`girth(H_left) ≤ 2 min_{s ∈ T} ord(s) ≤ 2 max_{g ∈ G} ord(g)`. -/
theorem proposition_C_5 {G : Type*} [Group G] [Fintype G] (a b : GA G)
    (ha : IsTrinomial a) (hb : IsTrinomial b) :
    (∀ s ∈ transitions a b, ∃ (u : (Fin 2 × G) ⊕ G) (p : (tannerGraph (Hleft a b)).Walk u u),
        p.IsCycle ∧ p.length = 2 * orderOf s) ∧
      girth (Hleft a b) ≤ 2 * ⨅ s ∈ transitions a b, (orderOf s : ℕ∞) ∧
      2 * ⨅ s ∈ transitions a b, (orderOf s : ℕ∞) ≤ 2 * ⨆ g : G, (orderOf g : ℕ∞) := by sorry

end ZSZLPCodes
