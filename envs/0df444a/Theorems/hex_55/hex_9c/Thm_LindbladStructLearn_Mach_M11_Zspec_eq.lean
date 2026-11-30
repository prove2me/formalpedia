-- Prove2me | Theorems.hex_55.hex_9c.Thm_LindbladStructLearn_Mach_M11_Zspec_eq
-- name    : LindbladStructLearn.Mach.M11.Zspec_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:51:27.69295+00:00
-- url     : https://prove2.me/theorems/559c2736-5530-55d8-8835-4cba7da147fa
-- title:
--   The machine error map agrees with the rounded Ursell error map
-- statement:
--   Let $\mathrm{ex},\mathrm{el}:\mathbb N\to\mathbb C$ be coefficient vectors indexed by record numbers and $\mathrm{ex}',\mathrm{el}':\mathrm{Idx}(n,k)\to\mathbb C$ the corresponding vectors indexed by Pauli pairs, related by $\mathrm{ex}(\mathrm{oN}(D))=\mathrm{ex}'(Q_D)$ and $\mathrm{el}(\mathrm{oN}(D))=\mathrm{el}'(Q_D)$ for every valid in-range digit vector $D$ encoding an index pair $Q_D$. Then for every index record $j<K$ and the index $a$ with $a=Q_j$,
--   $$\mathrm{Zspec}(t,\tau,\mathrm{ex},\mathrm{el},D_j)=\mathrm{round}_\tau\big(\widehat F_K(t,\mathrm{ex}',\mathrm{el}')\big)_a .$$
--
--   Here $\widehat F_K$ (`Urs.FKhat`) is the error map of Algorithm 4 built from the rooted Ursell transform, and `Zspec` is its digit-vector version computed by the machine (subset enumeration by bit masks, transposed pairs for restrictions with $P_1=I$). The lemma is the correctness bridge between the second update pass and the mathematical algorithm.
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
theorem Zspec_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t τ : ℝ) (ex el : ℕ → ℂ) (ex' el' : Idx n k → ℂ)
    (hex : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, ex (oN k n D) = ex' ⟨pairOf n k D, h⟩)
    (hel : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, el (oN k n D) = el' ⟨pairOf n k D, h⟩)
    (j : ℕ) (hj : j < Kc k n) (h : isIdxD k (Dseq k n j)) (a : Idx n k) (ha : a.1 = pairOf n k (Dseq k n j)) :
    Zspec k n t τ ex el (Dseq k n j) = roundVec τ (Urs.FKhat n k t ex' el') a := by sorry
end LindbladStructLearn.Mach.M11
