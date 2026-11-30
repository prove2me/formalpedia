-- Prove2me | Theorems.hex_9c.hex_41.Thm_LindbladStructLearn_Mach_M11_Wspec_eq
-- name    : LindbladStructLearn.Mach.M11.Wspec_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:51:35.106366+00:00
-- url     : https://prove2.me/theorems/9c41da68-aede-5b5e-a272-487ca7da6a46
-- title:
--   The machine column lists compute the matrix $V=A^{-1}$
-- statement:
--   Let $Z:\mathbb N\to\mathbb C$ and $Z':\mathrm{Idx}(n,k)\to\mathbb C$ be related by $Z(\mathrm{oN}(D))=Z'(Q_D)$ for every valid in-range digit vector $D$ encoding an index pair $Q_D$. Then for every index record $j<K$ and the index $a=Q_j$,
--   $$\mathrm{Wspec}(Z)_j=(V Z')_a ,$$
--   where $V$ (`Vmat`) is the explicit inverse of the transfer matrix $A$ of Algorithm 4 on index pairs, and $\mathrm{Wspec}(Z)_j$ sums $c\,Z_b$ over the entries $(j,c)$ of the column lists $\mathrm{pushAll}(D_b)$ produced by the machine for each index record $b$.
--
--   The lemma identifies the sparse column enumeration of the third update pass with the matrix–vector product $A^{-1}Z'$.
--
--   **Formalization Note** This lemma is one step of the machine-level proof of Theorem 1.1 for the program `prog11 k`, which implements Algorithm 4 with the rooted-Ursell error map `FKhat`. The machine model (`MState`, `Exec2`, `Runs`, `DetRun`, `Reach`, `mass`, `wexp`), the program and its memory layout (record addresses `recA`, scratch cells `scC`, mask buffer `mbC`, backup cells `bkC`) and the specification functions are defined in `Definitions.Def_LindbladStructLearn_Learner11` and the definition files it imports. Throughout, a record index $j<K=K_c(k,n)$ enumerates digit vectors $D_j$ (`Dseq`) that encode Pauli pairs $Q_j=$ `pairOf` $D_j$ of support size at most $k$; `isIdxD` singles out the records that encode an index pair ($Q_{j,1}\neq I$).
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Theorem 1.1 and Algorithm 4 (Section 5), implemented on the mission's log-cost RAM model; corrected via the rooted Ursell transform (see the mission discussion)

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem Wspec_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (Z : ℕ → ℂ) (Z' : Idx n k → ℂ)
    (hZ : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, Z (oN k n D) = Z' ⟨pairOf n k D, h⟩)
    (j : ℕ) (hj : j < Kc k n) (h : isIdxD k (Dseq k n j)) (a : Idx n k) (ha : a.1 = pairOf n k (Dseq k n j)) :
    Wspec k n Z j = (Vmat n k).mulVec Z' a := by sorry
end LindbladStructLearn.Mach.M11
