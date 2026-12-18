-- Prove2me | Theorems.hex_95.hex_55.Thm_QBehNSA_lemma_S4
-- name    : QBehNSA.lemma_S4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:58.408873+00:00
-- url     : https://prove2.me/theorems/9555b261-3247-5b43-a634-5d31b3375d59
-- title:
--   Lemma S4 — $\overline{\mathcal C_q}\subseteq\mathcal C_{qc}$ in every finite binary-output scenario
-- statement:
--   In any fixed finite bipartite scenario with binary outputs (finite input sets $X$, $Y$), every $p$ in the closure of the finite-dimensional tensor-product correlations has a representation $p(a,b\mid i,j)=\langle\psi,A^a_iB^b_j\psi\rangle$ (S8), where $\psi$ is a unit vector in a complex Hilbert space, $A_i,B_j$ are orthogonal projections, $A_iB_j=B_jA_i$ for every $i,j$, and $A^1_i=A_i$, $A^0_i=I-A_i$, $B^1_j=B_j$, $B^0_j=I-B_j$. That is, $\mathcal C_{qa}(X,Y)\subseteq\mathcal C_{qc}(X,Y)$.
--
--   Differences from the source:
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Lemma S4, p. 7, Eq. (S8)

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models

namespace QBehNSA

/-- **Lemma S4.** arXiv:2609.18865v1, Lemma S4, p. 7. In any fixed finite bipartite scenario with
binary outputs (finite input sets `X`, `Y` of any size), every `p` in the closure of the
finite-dimensional tensor-product correlations has a representation
`p(a,b|i,j) = ⟨ψ, A^a_i B^b_j ψ⟩` with `ψ` a unit vector of a complex Hilbert space, `A_i`, `B_j`
orthogonal projections and `A_i B_j = B_j A_i`; i.e. `closure C_q ⊆ C_qc`. -/
theorem lemma_S4 (X Y : Type) [Fintype X] [Fintype Y] : Cqa X Y 2 2 ⊆ Cqc X Y := by sorry

end QBehNSA
