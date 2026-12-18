-- Prove2me | Theorems.hex_81.hex_8f.Thm_MittenQLDPC_lemma_3
-- name    : MittenQLDPC.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:49.624821+00:00
-- url     : https://prove2.me/theorems/818f44b7-8954-5c00-83ea-bb56604c98ab
-- title:
--   Lemma 3 — magic port $\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B)$: $d_X=d_B$, $d_Z=d_{\rm rep}$, $d=\min(d_{\rm rep},d_B)$
-- statement:
--   Let $G$ be a finite group and $B=[b_0\ b_1]\in\mathbb F_2[G]^{1\times2}$ with $R(b_1)$ invertible (as for $B$ in Definition 4), $d_B=d(R(B))$, and $d_{\rm rep}\ge1$. Then $d_X(\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B))=d_B$ and $d_Z(\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B))=d_{\rm rep}$ (E1); consequently $d(\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B))=\min(d_{\rm rep},d_B)$ (E2).
--
--   Differences from the source:
--   - generalization: B as in Definition 4 (G non-abelian, B = [h₁+h₂+h₃, e+h₄+h₅] with distinct elements, R(b₁) full rank) → any finite G and any b₀, b₁ with R(b₁) invertible; reason: the proof (pp. 51-53) and the upper bound via Theorem 7 use only the invertibility of R(b₁); every B of Definition 4 is an instance (allowed by the brief)
--   - encoding: Rep(d_rep), d_rep a positive integer (the paper uses odd d_rep ≥ 3 but no statement restricts it) → d : ℕ with 1 ≤ d; Rep(1) is the empty 0×1 check matrix; reason: Rep(d) is undefined at d = 0; every d_rep the paper allows is covered
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
-- source:
--   arXiv:2607.28795v2, Lemma 3, p. 51

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Lemma 3** (Distance of the magic port code, arXiv:2607.28795v2, p. 51), stated for every finite
group `G` and every `B = [b₀ b₁]` with `R(b₁)` invertible (as for `B` in Definition 4). With
`d_B = d(R(B))` and every `d_rep ≥ 1`:
`d_X(LP(Rep(d_rep), B)) = d_B` and `d_Z(LP(Rep(d_rep), B)) = d_rep` (E1); consequently
`d(LP(Rep(d_rep), B)) = min(d_rep, d_B)` (E2). -/
theorem lemma_3 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (b₀ b₁ : GA G) (hb : IsUnit (Rrep b₁)) (d : ℕ) (hd : 1 ≤ d) :
    lpDX (repMat d) (row2 b₀ b₁) = dR (row2 b₀ b₁) ∧
    lpDZ (repMat d) (row2 b₀ b₁) = (d : ℕ∞) ∧
    lpD (repMat d) (row2 b₀ b₁) = min (d : ℕ∞) (dR (row2 b₀ b₁)) := by sorry

end MittenQLDPC
