-- Prove2me | Theorems.hex_7d.hex_04.Thm_DepthOneCSS_eq_19
-- name    : DepthOneCSS.eq_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:14.849059+00:00
-- url     : https://prove2.me/theorems/7d04d48d-74ee-52eb-b7ec-50afd32657ab
-- title:
--   Eq. (19) — $d_{\mathrm{part}}(Q;B)\le d_Z(S)$ for every partition keeping each $F_i$ in one part
-- statement:
--   For positive CSS codes $S$, $K$ and any $M$, $N$ (whatever the twist and the kernel):
--
--   1. For every partition $B$ of the qubits of $Q$ in which each set $F_i$ lies inside one part, $d_{\mathrm{part}}(Q;B)\le d_Z(S)$.
--   2. The gate supports of $D_\oplus$ form such a partition when the seed gate acts on every seed qubit: if seed blocks $G_j$ cover the seed qubits, are pairwise disjoint, and sets $F_i$ sharing a qubit have their indices in the same block, the partition into the unions $\bigcup_{i\in G_j}F_i$ (other qubits singletons) satisfies $d_{\mathrm{part}}\le d_Z(S)$.
--   3. For disjoint sets, the partition into the sets $F_i$ together with singletons for the other kernel qubits satisfies $d_{\mathrm{part}}\le d_Z(S)$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - reading: 'the gate supports of D⊕ form such a partition when the seed gate D acts on every seed qubit' → for seed blocks G_j covering σ, pairwise disjoint, with sets F_i sharing a qubit indexed in one block, the partition into ⋃_{i∈G_j} F_i (other qubits singletons) satisfies the bound; reason: these are the gate supports of D⊕ described in Sec. IV C (milestone parity_structure (c))
-- source:
--   arXiv:2610.06730v1, Eq. (19) (Section IV C, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eq. (19) (Sec. IV C, pp. 7-8). For every partition `B` of the qubits of `Q` in which each set
`F_i` lies inside one part, whatever the twist and the kernel, `d_part(Q; B) ≤ d_Z(S)`. The gate
supports of `D⊕` form such a partition when the seed gate acts on every seed qubit: for seed
blocks `G_j` covering the seed qubits, pairwise disjoint, such that sets `F_i` sharing a qubit
have their indices in the same block, the partition into the unions `⋃_{i ∈ G_j} F_i` (and
singletons) qualifies. For disjoint sets, `B` can also be the sets `F_i` together with singletons
for the other kernel qubits. -/
theorem eq_19 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (∀ (β : Type) [DecidableEq β] (B : σ ⊕ κ → β),
      (∀ i, ∀ x ∈ setF M i, B x = B (Sum.inl i)) →
        (coupledCode S K M N).partDist B ≤ S.dZ) ∧
    (∀ (J : Type) [Fintype J] [DecidableEq J] (G : J → Finset σ),
      (∀ i, ∃ j, i ∈ G j) → (∀ j j', j ≠ j' → Disjoint (G j) (G j')) →
      (∀ j j' i i', i ∈ G j → i' ∈ G j' → (setF M i ∩ setF M i').Nonempty → j = j') →
        (coupledCode S K M N).partDist
          (open Classical in fun x : σ ⊕ κ =>
            if h : ∃ j, x ∈ (G j).biUnion (setF M) then (Sum.inl h.choose : J ⊕ (σ ⊕ κ))
            else Sum.inr x) ≤ S.dZ) ∧
    (SetsDisjoint M → (coupledCode S K M N).partDist (partitionF M) ≤ S.dZ) := by sorry

end DepthOneCSS
