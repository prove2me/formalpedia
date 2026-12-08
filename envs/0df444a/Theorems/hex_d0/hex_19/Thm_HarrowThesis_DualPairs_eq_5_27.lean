-- Prove2me | Theorems.hex_d0.hex_19.Thm_HarrowThesis_DualPairs_eq_5_27
-- name    : HarrowThesis.DualPairs.eq_5_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:12.234402+00:00
-- url     : https://prove2.me/theorems/d0196822-603f-57f9-a444-ea391b7d1901
-- title:
--   Eq. (5.27) — U_{d_A} × U_{d_B} on Sym^n(ℂ^{d_A} ⊗ ℂ^{d_B}) is a dual pair and W ≅ ⊕_{λ∈I_{min(d_A,d_B),n}} Q^{d_A}_λ ⊗ Q^{d_B}_λ
-- statement:
--   Let $W:=\big((\mathbb C^{d_A}\otimes\mathbb C^{d_B})^{\otimes n}\big)^{\mathcal S_n}=\{|v\rangle:P(s)|v\rangle=|v\rangle\ \forall s\in\mathcal S_n\}$ (5.26), with $(U_A,U_B)\in\mathcal U_{d_A}\times\mathcal U_{d_B}$ acting by $(U_A\otimes U_B)^{\otimes n}$. Then $\mathcal U_{d_A}$ and $\mathcal U_{d_B}$ generate algebras that are double commutants in $\mathrm{End}(W)$, and $W$ decomposes under $\mathcal U_{d_A}\times\mathcal U_{d_B}$ as
--   $$W\overset{\mathcal U_{d_A}\times\mathcal U_{d_B}}{\cong}\bigoplus_{\lambda\in\mathcal I_{d,n}}\mathcal Q^{d_A}_\lambda\otimes\mathcal Q^{d_B}_\lambda,\qquad d=\min(d_A,d_B).$$
--
--   Differences from the source:
--   - encoding: "$\mathcal U_{d_A}$ and $\mathcal U_{d_B}$ generate algebras that are double commutants" → $\operatorname{span}\{(U_A\otimes I)^{\otimes n}|_W\}$ and $\operatorname{span}\{(I\otimes U_B)^{\otimes n}|_W\}$ are each other's commutants in $\mathrm{End}(W)$ (condition (2) of Proposition 5.1 for $G=\mathcal U_{d_A}$, $K=\mathcal U_{d_B}$); reason: these are $\gamma(\mathbb C[G\times\{e\}])$ and $\gamma(\mathbb C[\{e\}\times K])$ for the action $(U_A\otimes U_B)^{\otimes n}$ restricted to $W$.
--   - encoding: $W\cong\bigoplus_\lambda\mathcal Q^{d_A}_\lambda\otimes\mathcal Q^{d_B}_\lambda$ → an isometry $V$ from $\bigoplus_{\lambda}\mathcal Q^{d_A}_\lambda\otimes\mathcal Q^{d_B}_\lambda$ onto $W$ with $(U_A\otimes U_B)^{\otimes n}V=V\bigoplus_\lambda q^{d_A}_\lambda(U_A)\otimes q^{d_B}_\lambda(U_B)$ for all unitaries; $\lambda\in\mathcal I_{d,n}$ viewed in $\mathcal I_{d_A,n}$ and $\mathcal I_{d_B,n}$; reason: $\cong$ is a unitary change of basis (p. 117); a partition with at most $\min(d_A,d_B)$ parts has at most $d_A$ and at most $d_B$ parts.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (5.27) (unnumbered, §5.4, PDF 124), with (5.26), p. 124

import Mathlib
import Definitions.hex_c5.hex_88.Def_HarrowThesis_DualPairs_RepBasics
import Definitions.hex_ee.hex_6b.Def_HarrowThesis_DualPairs_SchurData

open scoped Matrix

namespace HarrowThesis.DualPairs

open QAlgorithms QAlgorithms.Schur

attribute [local instance] Classical.propDecidable

/-- **Eq. (5.27)** (Harrow, arXiv:quant-ph/0512255v1, §5.4, p. 124). Let
`W = ((ℂ^{d_A} ⊗ ℂ^{d_B})^{⊗n})^{S_n}` (5.26), with `(U_A, U_B) ∈ U_{d_A} × U_{d_B}` acting by
`(U_A ⊗ U_B)^{⊗n}`, and `d = min(d_A, d_B)`. Then
(i) `U_{d_A}` and `U_{d_B}` generate algebras that are double commutants in `End(W)`:
`span{(U_A ⊗ I)^{⊗n}|_W}` and `span{(I ⊗ U_B)^{⊗n}|_W}` are each other's commutants;
(ii) `W ≅_{U_{d_A} × U_{d_B}} ⊕_{λ ∈ I_{d,n}} Q^{d_A}_λ ⊗ Q^{d_B}_λ`: there is an isometry `V` from
`⊕_λ Q^{d_A}_λ ⊗ Q^{d_B}_λ` onto `W` with `(U_A ⊗ U_B)^{⊗n} V = V (⊕_λ q^{d_A}_λ(U_A) ⊗ q^{d_B}_λ(U_B))`. -/
theorem eq_5_27 (dA dB n : ℕ) :
    AreDoubleCommutants
      (Set.range fun UA : Matrix.unitaryGroup (Fin dA) ℂ =>
        compress (symSubspace (Fin dA × Fin dB) n)
          (piKron n (Matrix.kronecker (UA : Matrix (Fin dA) (Fin dA) ℂ) 1)))
      (Set.range fun UB : Matrix.unitaryGroup (Fin dB) ℂ =>
        compress (symSubspace (Fin dA × Fin dB) n)
          (piKron n (Matrix.kronecker 1 (UB : Matrix (Fin dB) (Fin dB) ℂ)))) ∧
    ∃ V : Matrix (Fin n → Fin dA × Fin dB)
        (Σ la : Partition (min dA dB) n,
          Fin (dimQ (Partition.castLE (min_le_left dA dB) la)) ×
            Fin (dimQ (Partition.castLE (min_le_right dA dB) la))) ℂ,
      Vᴴ * V = 1 ∧
      LinearMap.range (Matrix.toEuclideanLin V) = symSubspace (Fin dA × Fin dB) n ∧
      ∀ UA ∈ Matrix.unitaryGroup (Fin dA) ℂ, ∀ UB ∈ Matrix.unitaryGroup (Fin dB) ℂ,
        piKron n (Matrix.kronecker UA UB) * V =
          V * Matrix.blockDiagonal' fun la : Partition (min dA dB) n =>
            Matrix.kronecker (qMat (Partition.castLE (min_le_left dA dB) la) UA)
              (qMat (Partition.castLE (min_le_right dA dB) la) UB) := by sorry

end HarrowThesis.DualPairs
