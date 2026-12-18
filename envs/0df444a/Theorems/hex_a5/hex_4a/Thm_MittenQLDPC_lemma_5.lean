-- Prove2me | Theorems.hex_a5.hex_4a.Thm_MittenQLDPC_lemma_5
-- name    : MittenQLDPC.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:50.361976+00:00
-- url     : https://prove2.me/theorems/a54aabf5-a48d-5058-8473-29f77378c729
-- title:
--   Lemma 5 — cleaning: logical $X$ classes of $\mathrm{Merge}_{II}$ live on $\mathrm{LP}(A,B)$, logical $Z$ classes of $\mathrm{Merge}_I$ on the magic port
-- statement:
--   In the setting of Appendix E.2 (a mitten code $\mathrm{LP}(A,B)$, $d_{\rm rep}\ge1$): every logical $X$ class of $\mathrm{Merge}_{II}$ (a coset $x+\operatorname{rowspace}H_X$ with $x\in\ker H_Z$) contains a representative supported only on the qubits of the processor code $\mathrm{LP}(A,B)$; every logical $Z$ class of $\mathrm{Merge}_I$ contains a representative supported only on the qubits of the magic port $\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B)$.
--
--   Differences from the source:
--   - encoding: a mitten code (Definition 4) → IsMittenCode a₀ a₁ b₀ b₁: canonical form (1) with pairwise distinct group elements in each entry (check weight 9), L(a₁) and R(b₁) invertible, G non-abelian; code LP(row2 a₀ a₁, row2 b₀ b₁); reason: this is Definition 4; the 20% rate is a consequence of the full-rank condition (Theorems 1, 4), not an extra hypothesis
--   - reading: η_I, η_II have e "in the two columns corresponding to the marked information bits" (p. 53, Figure 6) → η has e at the first column of Rep(d_rep) and at the first column of the 1×2 factor (b₀ resp. a₀, the free column carrying the canonical logicals of Theorem 1), 0 elsewhere; reason: Figure 6 hatches the a₀/b₀ bit and the Rep bit where the logical indicator sits; the canonical X̄ (resp. Z̄) logicals live on these columns (Theorem 1, proof of Lemma 5); for Rep(d) the first and the last column are exchanged by the reversal symmetry of Rep(d), so either choice gives an equivalent code
--   - encoding: "supported only on the processor code LP(A,B)" / "on the magic port LP(Rep(d_rep),B)" → the qubit subsets IsProcessorQubitII (first-block rows of A's columns and the second-block row of A in Merge_II) and IsPortQubitI (first-block columns of B and the second-block column of B's row in Merge_I); reason: these are exactly the qubits of the component codes inside the merged LP codes (Appendix E.2)
--   - encoding: Rep(d_rep), d_rep a positive integer (the paper uses odd d_rep ≥ 3 but no statement restricts it) → d : ℕ with 1 ≤ d; Rep(1) is the empty 0×1 check matrix; reason: Rep(d) is undefined at d = 0; every d_rep the paper allows is covered
-- source:
--   arXiv:2607.28795v2, Lemma 5, p. 54

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Lemma 5** (Cleaning logical support, arXiv:2607.28795v2, p. 54). In the setting of
Appendix E.2 (a mitten code `LP(A, B)`, `d_rep ≥ 1`): every logical `X` class of `Merge_II` (a coset
`x + rowspace H_X` with `x ∈ ker H_Z` of `Merge_II`) contains a representative supported only on the
qubits of the processor code `LP(A, B)`; every logical `Z` class of `Merge_I` contains a
representative supported only on the qubits of the magic port `LP(Rep(d_rep), B)`. -/
theorem lemma_5 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (hM : IsMittenCode a₀ a₁ b₀ b₁) (d : ℕ) (hd : 1 ≤ d) :
    (∀ x, lpHZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁) *ᵥ x = 0 →
      ∃ x', x' - x ∈ rowSpace (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) ∧
        ∀ q, ¬ IsProcessorQubitII q → x' q = 0) ∧
    (∀ z, lpHX (repMat d) (mergeFactor d (row2 b₀ b₁)) *ᵥ z = 0 →
      ∃ z', z' - z ∈ rowSpace (lpHZ (repMat d) (mergeFactor d (row2 b₀ b₁))) ∧
        ∀ q, ¬ IsPortQubitI q → z' q = 0) := by sorry

end MittenQLDPC
