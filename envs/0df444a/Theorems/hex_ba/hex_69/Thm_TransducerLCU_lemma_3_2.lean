-- Prove2me | Theorems.hex_ba.hex_69.Thm_TransducerLCU_lemma_3_2
-- name    : TransducerLCU.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:03.645691+00:00
-- url     : https://prove2.me/theorems/ba695c49-abde-51ad-b63d-66343dad13ac
-- title:
--   Lemma 3.2 (transducer for pure transducer composition) — $w(S)\le L-1+\sum_jw(S_j)$, $K(S)\le\max_jK(S_j)+(L-1)(1+\max_jw(S_j))$, one select call
-- statement:
--   Let $L\ge1$, let $H_{\mathrm{pub}}$ be a finite-dimensional space and let $H^{(0)}_{\mathrm{priv}},\dots,H^{(L-1)}_{\mathrm{priv}}$ be finite-dimensional private spaces. There are fixed permutations of basis states $\Pi_0,\Pi_1$, depending only on $L$ and the spaces (the block reordering of Eq. (47)), with the following property. Let $S_j=[D_j,E_j;B_j,T_j]$ ($0\le j\le L-1$) be transducers of $V_j$ with catalyst maps $\Gamma_j$ and $I-T_j$ invertible. Then $S=\Pi_1\big(\bigoplus_jS_j\big)\Pi_0$, i.e. one query to the select oracle of the $S_j$ between fixed permutations, has $I-T$ invertible and is a transducer of $V=V_{L-1}\cdots V_1V_0$ with a catalyst map $\Gamma$ such that
--   $$w(S)=\|\Gamma\|^2\le L-1+\sum_{j=0}^{L-1}w(S_j)\quad(45),\qquad K(S)\le\max_jK(S_j)+(L-1)\big(1+\max_jw(S_j)\big)\quad(46).$$
--
--   Differences from the source:
--   - reading: 'using one query to the select oracle of S_j' → S = (⊕_j S_j) with rows and columns relabelled by fixed bijections σ₁, σ₀ of basis states, quantified before the S_j; reason: Eq. (47) is such a block reordering of ⊕_j S_j; uniformity in the S_j is what makes the clause non-trivial
--   - encoding: K(S_j) for each j (invertibility of I − T_j implicit); K(S) for the composite → hypothesis IsUnit (1 − T_j) for every j; IsUnit (1 − T) is part of the conclusion; reason: K(S) = ‖(I − T)⁻¹‖ is only defined for invertible I − T (Lemma 2.7, Eq. (14))
--   - encoding: V_j unitaries of the same dimension → all V_j on one public space ι; unitarity not assumed; reason: a transducer action with I − T_j invertible is unitary (Lemma 2.7(1)), so no instance changes
--   - encoding: 0 ≤ j ≤ L − 1 (L ≥ 1 implicit), max_j → hypothesis 1 ≤ L; max_j as ⨆ over Fin L; reason: max over an empty index set is undefined; for L ≥ 1 the real supremum of a finite family is its maximum
--   - encoding: finite-dimensional Hilbert spaces / qubit registers, operators, spectral norm → coordinate spaces over finite index types (any dimension), complex matrices, the L2 operator norm (Matrix.Norms.L2Operator); reason: Lean convention; same instances (s qubits is the index type Fin (2^s))
-- source:
--   arXiv:2609.40073v1, Lemma 3.2, p. 17

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Lemma 3.2** (Transducer for pure transducer composition; arXiv:2609.40073v1, p. 17,
construction Eq. (47)). Let `L ≥ 1`. For every public space `H_pub` and private spaces
`H_priv^(0), …, H_priv^(L−1)` there are fixed permutations of basis states `σ_0, σ_1` (depending only
on `L` and the spaces; the block reorderings of Eq. (47)) such that: for all transducers
`S_j = [D_j, E_j; B_j, T_j]` of `V_j` with catalyst maps `Γ_j` and `I − T_j` invertible
(`0 ≤ j ≤ L − 1`), the operator `S = Π_1 (⊕_j S_j) Π_0` (one query to the select oracle of the `S_j`,
followed and preceded by the permutations) is a transducer of `V = V_{L−1} ⋯ V_1 V_0` with `I − T`
invertible, a catalyst map `Γ` with
  `w(S) = ‖Γ‖² ≤ L − 1 + Σ_j w(S_j)`   (45)
and `K(S) ≤ max_j K(S_j) + (L − 1)(1 + max_j w(S_j))`   (46). -/
theorem lemma_3_2 (L : ℕ) (hL : 1 ≤ L) {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Fin L → Type) [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)] :
    ∃ (n : ℕ) (σ₀ σ₁ : ι ⊕ Fin n ≃ (Σ j : Fin L, ι ⊕ K j)),
      ∀ (V : Fin L → Matrix ι ι ℂ) (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ)
        (Γ : ∀ j, Matrix (K j) ι ℂ),
        (∀ j, IsTransducer (S j) (V j) (Γ j)) → (∀ j, IsUnit (1 - tBlock (S j))) →
        IsUnit (1 - tBlock ((Matrix.blockDiagonal' S).submatrix σ₁ σ₀)) ∧
        ∃ Γc : Matrix (Fin n) ι ℂ,
          IsTransducer ((Matrix.blockDiagonal' S).submatrix σ₁ σ₀) (orderedProd V) Γc ∧
          wComplexity Γc ≤ (L - 1 : ℝ) + ∑ j, wComplexity (Γ j) ∧
          resolventNorm ((Matrix.blockDiagonal' S).submatrix σ₁ σ₀) ≤
            (⨆ j, resolventNorm (S j)) + (L - 1 : ℝ) * (1 + ⨆ j, wComplexity (Γ j)) := by sorry

end TransducerLCU
