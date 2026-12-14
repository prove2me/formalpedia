-- Prove2me | Theorems.hex_94.hex_f8.Thm_MittenQLDPC_proposition_4
-- name    : MittenQLDPC.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:40.522118+00:00
-- url     : https://prove2.me/theorems/94f86499-fe5b-5c76-a491-e17c000182a8
-- title:
--   Proposition 4 — commutator distance bound $d_{A_L}\le(|I_i|+|I_j|)\,|[G,G]|$
-- statement:
--   Let $G$ be a finite group, $K=[G,G]$, $\sigma=\sum_{k\in K}k$, and $A=[a_1,\dots,a_m]\in\mathbb F_2[G]^{1\times m}$ with $a_i=\sum_{g\in I_i}g$ for $I_i\subseteq G$. For every pair $i<j$ with $a_i\sigma\ne0$ or $a_j\sigma\ne0$, the classical code $A_L=L(A)$ has distance $d_{A_L}\le(|I_i|+|I_j|)\cdot|K|$ (G16).
--
--   Differences from the source:
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
--   - encoding: |K|, indices 1 ≤ i < j ≤ m → Nat.card (commutator G); i j : Fin m with i < j; reason: relabelling; same quantities
-- source:
--   arXiv:2607.28795v2, Proposition 4, p. 64

import Mathlib
import Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Proposition 4** (Commutator distance bound, arXiv:2607.28795v2, p. 64). Let `G` be a finite
group, `K = [G, G]`, `σ = Σ_{k∈K} k`, and `A = [a₁, …, a_m] ∈ R^{1×m}` with `a_i = Σ_{g∈I_i} g`
for index sets `I_i ⊆ G`. For every pair `i < j` with `a_i σ ≠ 0` or `a_j σ ≠ 0`,
`d_{A_L} ≤ (|I_i| + |I_j|) · |K|` (G16), where `d_{A_L}` is the least weight of a nonzero
`u ∈ F₂^{m|G|}` with `L(A) u = 0` (G15). -/
theorem proposition_4 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ} (I : Fin m → Finset G) (i j : Fin m) (hij : i < j)
    (hσ : (∑ g ∈ I i, gOf g) * commSum G ≠ 0 ∨ (∑ g ∈ I j, gOf g) * commSum G ≠ 0) :
    dL (fun (_ : Fin 1) (l : Fin m) => ∑ g ∈ I l, gOf g) ≤
      (((I i).card + (I j).card) * Nat.card (commutator G) : ℕ) := by sorry

end MittenQLDPC
