-- Prove2me | Theorems.hex_c2.hex_60.Thm_DepthOneCSS_parity_structure
-- name    : DepthOneCSS.parity_structure
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:08.396534+00:00
-- url     : https://prove2.me/theorems/c2603747-b5d7-55fa-9fd4-4397dfff6484
-- title:
--   Parity layers of product gates — transversal $T$ gives $\prod_iT(F_i)$; product gates give disjoint layers on the sets $F_i$ or on unions of them
-- statement:
--   (a) For transversal $T=\mathrm{diag}(1,e^{i\pi/4})$ on every seed qubit, $D_\oplus=\prod_iT(F_i)$ up to a global phase. (b) For $D=\bigotimes_iD_i$ with single-qubit diagonal gates $D_i$ (phases $e^{i\theta_i(s_i)}$) and disjoint sets, $D_\oplus$ is the product of the gates applying $D_i$ to the parity of $F_i$, each supported on $F_i$, and these supports are disjoint. (c) If $D=\prod_jD_j$ with $D_j$ diagonal and supported on $G_j$ (its phase depends only on the bits of $G_j$), the $G_j$ pairwise disjoint, then $D_\oplus=\prod_j(D_j)_\oplus$, and $(D_j)_\oplus$ applies $D_j$ to the parities of the sets $F_i$, $i\in G_j$, as one gate supported on $\bigcup_{i\in G_j}F_i$; these gates are disjoint when sets $F_i$ sharing a qubit have their indices in the same $G_j$.
--
--   Differences from the source:
--   - encoding: 'up to a global phase' → ∃ c with |c| = 1 and D⊕ = c · ∏_i T(F_i); reason: definition of a global phase
--   - encoding: D_j diagonal and supported on G_j; products of commuting gates → phase function of the bits of G_j; products as List.prod over Finset.univ.toList; reason: the gates are diagonal and commute, so the order is immaterial
--   - reading: 'of width max_i |F_i|', 'the width is the size of the largest union' → not a separate clause: the stated gate supports are F_i (resp. ⋃_{i∈G_j} F_i); reason: the width of a layer is the size of its largest gate support, which the support clauses fix
-- source:
--   arXiv:2610.06730v1, Parity layers of product gates (Section IV C, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Parity layers of product gates (Sec. IV C, p. 7).
(a) For transversal `T` on the seed (`T = diag(1, e^{iπ/4})` on every seed qubit),
`D⊕ = ∏_i T(F_i)` up to a global phase.
(b) For `D = ⊗_i D_i` of single-qubit diagonal gates (phases `e^{iθ_i(s_i)}`) and disjoint sets,
`D⊕` is the disjoint layer that applies `D_i` to the parity of `F_i` (a gate supported on `F_i`).
(c) If `D = ∏_j D_j` with each `D_j` diagonal and supported on a set `G_j` of seed qubits, the `G_j`
disjoint, then `D⊕ = ∏_j (D_j)⊕`, and `(D_j)⊕` applies `D_j` to the parities of the sets `F_i`,
`i ∈ G_j`, as one gate on their union; these gates are disjoint when sets `F_i` that share a
qubit have their indices in the same `G_j`. -/
theorem parity_structure {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) :
    (∃ c : ℂ, ‖c‖ = 1 ∧
      parityLayer M (fun s => ∑ i, Real.pi / 4 * ((s i).val : ℝ)) =
        c • ((univ.toList.map fun i => tParity (setF M i)).prod)) ∧
    (∀ θ : σ → ZMod 2 → ℝ, SetsDisjoint M →
      parityLayer M (fun s => ∑ i, θ i (s i)) =
          (univ.toList.map fun i => diagPhase fun x => θ i (parity (setF M i) x)).prod ∧
        (∀ i, SupportedOn (setF M i) (diagPhase fun x => θ i (parity (setF M i) x))) ∧
        ∀ i j, i ≠ j → Disjoint (setF M i) (setF M j)) ∧
    (∀ (J : Type) [Fintype J] [DecidableEq J] (G : J → Finset σ)
      (φ : (j : J) → ({i // i ∈ G j} → ZMod 2) → ℝ),
      (∀ j j', j ≠ j' → Disjoint (G j) (G j')) →
      parityLayer M (fun s => ∑ j, φ j (fun i => s i.1)) =
          (univ.toList.map fun j => parityLayer M (fun s => φ j (fun i => s i.1))).prod ∧
        (∀ j, SupportedOn ((G j).biUnion (setF M)) (parityLayer M (fun s => φ j (fun i => s i.1)))) ∧
        ((∀ j j' i i', i ∈ G j → i' ∈ G j' → (setF M i ∩ setF M i').Nonempty → j = j') →
          ∀ j j', j ≠ j' → Disjoint ((G j).biUnion (setF M)) ((G j').biUnion (setF M)))) := by sorry

end DepthOneCSS
