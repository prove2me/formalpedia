-- Prove2me | Theorems.hex_76.hex_e1.Thm_EPRPhase_claim_11_lemma_9
-- name    : EPRPhase.claim_11_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:49.212599+00:00
-- url     : https://prove2.me/theorems/76e11f4c-6865-5da6-a6bc-89b5cd74b467
-- title:
--   Claim 11 (proof of Lemma 9) — $\bar\alpha_0>\sqrt{(a-2-1/L)/(a-1)}$
-- statement:
--   Standing data of Appendix C.3: a real $a\ge4$, an integer $L\ge2$, the complete bipartite graph $K_{L,L-1}$ (left side of $L$, right side of $L-1$ vertices) and $M_{k,L}=aD(T_k(K_{L,L-1}))+A(T_k(K_{L,L-1}))$; $\lambda_1\ge\lambda_2\ge\cdots$ are eigenvalues with multiplicity. $N_{L-1,L}$ is the $L\times L$ matrix of Claim 9 with $k=L-1$, and $\bar\alpha\in\mathbb R^L$ (entries $\bar\alpha_0,\dots,\bar\alpha_{L-1}$) is its unit eigenvector for the largest eigenvalue with all entries positive. Claim 11. Such a vector exists, and $\bar\alpha_0>\sqrt{(a-2-1/L)/(a-1)}$ for every such vector.
--
--   Differences from the source:
--   - generalization: a > 4 (C.3.2, the gadget term aXX − YY − ZZ) → a ≥ 4; reason: C.3.4–C.3.5 work "for any a ≥ 4"; the statement for a ≥ 4 specializes to a > 4
--   - reading: the definite description ᾱ (the positive unit top eigenvector of N_{L−1,L}) → existence of a positive unit top eigenvector, and the bound for every such vector; reason: the description presupposes existence and uniqueness (Claims 4, 7); no largeness condition on L is added (the printed claim has none)
--   - generalization: L odd (C.3.5 opens "Now, assume L is odd") → every integer L ≥ 2; reason: the claim concerns N_{L−1,L} only and the proof never uses parity; the statement for every L ≥ 2 specializes to odd L
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 11 (proof of Lemma 9, Appendix C.3), p. 40

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

/-- Claim 11 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.5, p. 40).
`ᾱ₀ > √((a − 2 − 1/L)/(a − 1))`.

**Formalization Note** Standing data of Appendix C.3 (pp. 34–41): the real `a ≥ 4` (C.3.4–C.3.5
"for any `a ≥ 4`"; C.3.2 builds the gadget for `a > 4`) and the integer `L ≥ 2`. `K_{L,L−1}` has left
side `Fin L` and right side `Fin (L − 1)`; `T_k` is the token graph of Definition 3 (p. 34);
`M_{k,L} = Mmat a L k = a·D + A`. `eigDesc A i` is the `(i+1)`-th largest eigenvalue of `A` with
multiplicity (roots of the characteristic polynomial in decreasing order), so `λ₁ = eigDesc A 0`,
`λ₂ = eigDesc A 1`. `ᾱ ∈ ℝ^L` is the unit eigenvector of `N_{L−1,L} = Nmat a L (L − 1)` (indices
`0, …, L − 1`) for its largest eigenvalue with all entries positive (p. 40: the symmetrized form of the
positive top eigenvector of `M_{L−1,L}`). The definite description is stated as: such a vector exists,
and every such vector has first entry `> √((a − 2 − 1/L)/(a − 1))`. No largeness condition on `L` is
imposed (the printed claim has none), and `L` need not be odd: C.3.5 opens with "Now, assume `L` is
odd", but the claim concerns `N_{L−1,L}` only, and the statement for every `L ≥ 2` specializes to odd
`L`. -/
theorem claim_11_lemma_9 (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L) :
    (∃ v : Fin (L - 1 + 1) → ℝ, Nmat a L (L - 1) *ᵥ v = eigDesc (Nmat a L (L - 1)) 0 • v ∧
        ∑ i, v i ^ 2 = 1 ∧ ∀ i, 0 < v i) ∧
      ∀ v : Fin (L - 1 + 1) → ℝ, Nmat a L (L - 1) *ᵥ v = eigDesc (Nmat a L (L - 1)) 0 • v →
        ∑ i, v i ^ 2 = 1 → (∀ i, 0 < v i) →
        Real.sqrt ((a - 2 - 1 / L) / (a - 1)) < v 0 := by sorry

end EPRPhase
