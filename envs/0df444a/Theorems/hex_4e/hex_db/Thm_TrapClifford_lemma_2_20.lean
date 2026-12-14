-- Prove2me | Theorems.hex_4e.hex_db.Thm_TrapClifford_lemma_2_20
-- name    : TrapClifford.lemma_2_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:27.205041+00:00
-- url     : https://prove2.me/theorems/4edbd1c5-664f-5995-9a9d-2533a7af3f59
-- title:
--   Lemma 2.20 — $U_1\sigma U_2$ with uniform Borel factors and Mallows $\sigma$ is uniform on $\mathrm{GL}(n,\mathbb F_q)$
-- statement:
--   Let $U_1,U_2\leftarrow\mathrm{Unif}(U^*_n)$ and $\sigma\leftarrow M_{n,q}$ be independent, where $M_{n,q}$ is the Mallows distribution (Definition 2.19), $\Pr[\sigma]=(q-1)^nq^{\mathrm{In}(\sigma)}/\prod_{k=1}^n(q^k-1)$. Then $U_1\sigma U_2$ is uniform on $\mathrm{GL}(n,\mathbb F_q)$: for every $n\times n$ matrix $M$,
--   $$\Pr[U_1\sigma U_2=M]=\begin{cases}1/|\mathrm{GL}(n,\mathbb F_q)|,&M\text{ invertible},\\0,&\text{otherwise.}\end{cases}$$
--
--   This exact sampling identity lets trapdoored triangular factors produce pseudorandom invertible matrices (Theorem 2.17).
--
--   Differences from the source:
--   - encoding: M_{n,q}(σ) = |U*σU*| / |GL(n, F_q)| = (q−1)^n q^{In(σ)} / ∏(q^k − 1) → the closed form (q−1)^n q^{In(σ)} / ∏_{k=1}^n (q^k − 1); reason: Definition 2.19 asserts the two are equal; the closed form needs no Bruhat decomposition
--   - encoding: σ ∈ S_n a permutation matrix → σ.permMatrix (row i has its 1 in column σ(i)); reason: In(σ) = In(σ⁻¹), so the law of the product is the same in either convention
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 14, Lemma 2.20

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Lemma 2.20** (Hhan–Lee, arXiv:2610.01848v1, p. 14). If `U₁, U₂ ← Unif(U*_n)` and
`σ ← M_{n,q}` are sampled independently, then `U₁σU₂ ∼ Unif(GL(n, F_q))`: for every matrix `M`,
`Pr[U₁σU₂ = M] = 1/|GL(n, F_q)|` if `M` is invertible and `0` otherwise. -/
theorem lemma_2_20 (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) F) :
    (open Classical in
      ∑ σ : Equiv.Perm (Fin n), mallows (F := F) n σ *
        (((Finset.univ.filter fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
            p.1 ∈ invUpper F n ∧ p.2 ∈ invUpper F n ∧ p.1 * σ.permMatrix F * p.2 = M).card : ℝ) /
          (Nat.card (invUpper F n) : ℝ) ^ 2)) =
      (open Classical in if IsUnit M.det then 1 / (Nat.card (glMat F n) : ℝ) else 0) := by sorry

end TrapClifford
