-- Prove2me | Theorems.hex_c7.hex_17.Thm_MittenQLDPC_theorem_6
-- name    : MittenQLDPC.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:11.008483+00:00
-- url     : https://prove2.me/theorems/c717012b-4885-52dd-bc3e-374ba1b950d4
-- title:
--   Theorem 6 — end-to-end distance preservation of parallel magic-state injection
-- statement:
--   For a mitten code $\mathrm{LP}(A,B)$ (Definition 4), $A=[a_0\ a_1]$, $B=[b_0\ b_1]$, and every $d_{\rm rep}\ge1$, let $\delta=\min(d_{\rm rep},d(\mathrm{LP}(A,B)))$. Then $\min(d(\mathrm{Merge}_I),d(\mathrm{Merge}_{II}))\ge\delta$ (E23), and the surface-code stack $\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),\mathrm{Rep}(d_{\rm rep}))$, the magic port $\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B)$ and the processor code $\mathrm{LP}(A,B)$ also have distance at least $\delta$.
--
--   Differences from the source:
--   - encoding: a mitten code (Definition 4) → IsMittenCode a₀ a₁ b₀ b₁: canonical form (1) with pairwise distinct group elements in each entry (check weight 9), L(a₁) and R(b₁) invertible, G non-abelian; code LP(row2 a₀ a₁, row2 b₀ b₁); reason: this is Definition 4; the 20% rate is a consequence of the full-rank condition (Theorems 1, 4), not an extra hypothesis
--   - reading: η_I, η_II have e "in the two columns corresponding to the marked information bits" (p. 53, Figure 6) → η has e at the first column of Rep(d_rep) and at the first column of the 1×2 factor (b₀ resp. a₀, the free column carrying the canonical logicals of Theorem 1), 0 elsewhere; reason: Figure 6 hatches the a₀/b₀ bit and the Rep bit where the logical indicator sits; the canonical X̄ (resp. Z̄) logicals live on these columns (Theorem 1, proof of Lemma 5); for Rep(d) the first and the last column are exchanged by the reversal symmetry of Rep(d), so either choice gives an equivalent code
--   - encoding: Rep(d_rep), d_rep a positive integer (the paper uses odd d_rep ≥ 3 but no statement restricts it) → d : ℕ with 1 ≤ d; Rep(1) is the empty 0×1 check matrix; reason: Rep(d) is undefined at d = 0; every d_rep the paper allows is covered
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
--   - encoding: "the parallel magic state injection scheme illustrated in Figure 6" → the five codes of the scheme: Merge_I, Merge_II, LP(Rep, Rep), LP(Rep, B), LP(A, B); reason: Theorem 6 and its proof (p. 56) state the bound for exactly these codes
-- source:
--   arXiv:2607.28795v2, Theorem 6, p. 56

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Theorem 6** (End-to-end preservation of code distance, arXiv:2607.28795v2, p. 56). For a mitten
code `LP(A, B)` (Definition 4), `A = [a₀ a₁]`, `B = [b₀ b₁]`, and every `d_rep ≥ 1`, let
`δ = min(d_rep, d(LP(A, B)))`. Then `min(d(Merge_I), d(Merge_II)) ≥ δ` (E23), and the surface-code
stack `LP(Rep(d_rep), Rep(d_rep))`, the magic port `LP(Rep(d_rep), B)` and the processor code
`LP(A, B)` also have distance at least `δ`. -/
theorem theorem_6 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (hM : IsMittenCode a₀ a₁ b₀ b₁) (d : ℕ) (hd : 1 ≤ d) :
    min (d : ℕ∞) (lpD (row2 a₀ a₁) (row2 b₀ b₁)) ≤
        min (lpD (repMat d) (mergeFactor d (row2 b₀ b₁)))
          (lpD (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) ∧
      min (d : ℕ∞) (lpD (row2 a₀ a₁) (row2 b₀ b₁)) ≤ lpD (repMat (G := G) d) (repMat (G := G) d) ∧
      min (d : ℕ∞) (lpD (row2 a₀ a₁) (row2 b₀ b₁)) ≤ lpD (repMat d) (row2 b₀ b₁) ∧
      min (d : ℕ∞) (lpD (row2 a₀ a₁) (row2 b₀ b₁)) ≤ lpD (row2 a₀ a₁) (row2 b₀ b₁) := by sorry

end MittenQLDPC
