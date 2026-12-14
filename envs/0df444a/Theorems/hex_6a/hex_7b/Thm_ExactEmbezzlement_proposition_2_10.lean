-- Prove2me | Theorems.hex_6a.hex_7b.Thm_ExactEmbezzlement_proposition_2_10
-- name    : ExactEmbezzlement.proposition_2_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:09.374062+00:00
-- url     : https://prove2.me/theorems/6a7bcfa0-dcec-5bd2-a905-aab3c83c6a5f
-- title:
--   Proposition 2.10 — bipartite protocols survive compression by $P$, $P^\prime$, $Q$
-- statement:
--   Let $P\in M$, $P'\in M'$ be the support projections of the marginals of the unit vector $\psi$ on $M$ and $M'$, and $Q=PP'$. For contractions $R\in M_d\otimes M$, $T\in M'\otimes M_d$ the following are equivalent:
--
--   1. $(R,T,\psi)$ exactly embezzles $\varphi$ in $(M,M',H)$;
--   2. $(PRP,PTP,\psi)$ exactly embezzles $\varphi$ in $(PMP,PM'P,PH)$;
--   3. $(P'RP',P'TP',\psi)$ exactly embezzles $\varphi$ in $(P'MP',P'M'P',P'H)$;
--   4. $(QRQ,QTQ,\psi)$ exactly embezzles $\varphi$ in $(QMQ,QM'Q,QH)$.
--
--   This reduces every protocol to one with faithful marginals.
--
--   Differences from the source:
--   - encoding: the vector ψ regarded as an element of the compressed space → the orthogonal projection of ψ onto that subspace (`toSub`); reason: the support projections fix ψ (p. 8), so this is ψ itself
--   - encoding: Q = PP′ and the space QH → the closed subspace PH ∩ P′H (`qSubspace`); reason: P ∈ M and P′ ∈ M′ commute, so PP′ is the orthogonal projection onto PH ∩ P′H
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Proposition 2.10, p. 13 (PDF page 13)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Proposition 2.10 (arXiv:2605.22713v2, p. 13): with `P`, `P'` the support projections of the
marginals of `ψ` on `M`, `M'` and `Q = PP'` (range `PH ∩ P'H`), the bipartite protocol property
is equivalent for `(R, T, ψ)` in `(M, M', H)`, `(PRP, PTP, ψ)` in `(PMP, PM'P, PH)`,
`(P'RP', P'TP', ψ)` in `(P'MP', P'M'P', P'H)` and `(QRQ, QTQ, ψ)` in `(QMQ, QM'Q, QH)`. -/
theorem proposition_2_10 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hT : ∀ i j, T i j ∈ M.commutant)
    (hRc : IsContraction R) (hTc : IsContraction T) (hψ : ‖ψ‖ = 1) :
    let LP := supportSubspace (M : Set (H →L[ℂ] H)) ψ
    let LP' := supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ
    (IsBipartite M φ R T ψ ↔
      IsBipartiteIn (compressSet LP M) (compressSet LP M.commutant) φ
        (compressMat LP R) (compressMat LP T) (toSub LP ψ)) ∧
    (IsBipartite M φ R T ψ ↔
      IsBipartiteIn (compressSet LP' M) (compressSet LP' M.commutant) φ
        (compressMat LP' R) (compressMat LP' T) (toSub LP' ψ)) ∧
    (IsBipartite M φ R T ψ ↔
      IsBipartiteIn (compressSet (qSubspace M ψ) M) (compressSet (qSubspace M ψ) M.commutant) φ
        (compressMat (qSubspace M ψ) R) (compressMat (qSubspace M ψ) T)
        (toSub (qSubspace M ψ) ψ)) := by sorry

end ExactEmbezzlement
