-- Prove2me | Theorems.hex_7d.hex_17.Thm_ExactEmbezzlement_proposition_2_11
-- name    : ExactEmbezzlement.proposition_2_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:10.803713+00:00
-- url     : https://prove2.me/theorems/7d17d496-96c9-5788-90e0-cb5c7d991262
-- title:
--   Proposition 2.11 — monopartite protocols survive compression by $P$, $P^\prime$, $Q$ (corrected: $Q=PP^\prime$ defined)
-- statement:
--   Let $P\in M$, $P'\in M'$ be the support projections of the marginals of the unit vector $\psi$ on $M$ and $M'$, and $Q=PP'$. For a contraction $R\in M_d\otimes M$ the following are equivalent:
--
--   1. $(R,\psi)$ exactly embezzles $\varphi$ in $(M,H)$;
--   2. $(PRP,\psi)$ exactly embezzles $\varphi$ in $(PMP,PH)$;
--   3. $(P'RP',\psi)$ exactly embezzles $\varphi$ in $(P'MP',P'H)$;
--   4. $(QRQ,\psi)$ exactly embezzles $\varphi$ in $(QMQ,QH)$.
--
--   Differences from the source:
--   - correction: clause (4) uses Q without defining it → Q = PP′, as in Proposition 2.10; reason: the proof (p. 14) computes with Q = PP′ and the proposition is stated in parallel with Proposition 2.10
--   - encoding: the vector ψ regarded as an element of the compressed space → the orthogonal projection of ψ onto that subspace (`toSub`); reason: the support projections fix ψ (p. 8), so this is ψ itself
--   - encoding: Q = PP′ and the space QH → the closed subspace PH ∩ P′H (`qSubspace`); reason: P ∈ M and P′ ∈ M′ commute, so PP′ is the orthogonal projection onto PH ∩ P′H
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Proposition 2.11, p. 13 (PDF page 13)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Proposition 2.11 (arXiv:2605.22713v2, p. 13): with `P`, `P'` the support projections of the
marginals of `ψ` on `M`, `M'` and `Q = PP'` (range `PH ∩ P'H`; `Q` is used but not defined in the
statement, as in Proposition 2.10), the monopartite protocol property is equivalent for `(R, ψ)`
in `(M, H)`, `(PRP, ψ)` in `(PMP, PH)`, `(P'RP', ψ)` in `(P'MP', P'H)` and `(QRQ, ψ)` in
`(QMQ, QH)`. -/
theorem proposition_2_11 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hRc : IsContraction R) (hψ : ‖ψ‖ = 1) :
    let LP := supportSubspace (M : Set (H →L[ℂ] H)) ψ
    let LP' := supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ
    (IsMonopartite M φ R ψ ↔
      IsMonopartiteIn (compressSet LP M) φ (compressMat LP R) (toSub LP ψ)) ∧
    (IsMonopartite M φ R ψ ↔
      IsMonopartiteIn (compressSet LP' M) φ (compressMat LP' R) (toSub LP' ψ)) ∧
    (IsMonopartite M φ R ψ ↔
      IsMonopartiteIn (compressSet (qSubspace M ψ) M) φ (compressMat (qSubspace M ψ) R)
        (toSub (qSubspace M ψ) ψ)) := by sorry

end ExactEmbezzlement
