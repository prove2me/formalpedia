-- Prove2me | Theorems.hex_6d.hex_e8.Thm_LindbladStructLearn_Mach_M11_dur11
-- name    : LindbladStructLearn.Mach.M11.dur11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:57:40.479489+00:00
-- url     : https://prove2.me/theorems/6de85782-1316-41e3-854b-cab8f48662e9
-- title:
--   Theorem 1.1, the evolution-time and experiment-count bounds
-- statement:
--   Let $k,n,d\ge1$, $0<\varepsilon<g$, $0<\delta<1$, $t=c_0/g$ and $\eta=\eta_{11}(k,g,\varepsilon,d)$, and let $M=M(k,n,t,\eta,\delta)$ be the number of Phase I experiments. Then
--   $$M\,t\le D_1(k)\,\frac{g\,d^2\log(2n/\delta)}{\varepsilon^2},\qquad M\le D_2(k)\,\frac{g^2d^2\log(2n/\delta)}{\varepsilon^2},$$
--   with $D_1(k)=4\cdot65538\cdot32^k\,c_0C_1^2$ and $D_2(k)=4\cdot65538\cdot32^k\,C_1^2$.
--
--   These are the total evolution time and the number of experiments in Theorem 1.1; they follow from the Phase I sample bound $M=O(32^k\log(2n/\delta)/(t\eta^2))$ and $2^{T}<2g/\varepsilon$.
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
theorem dur11 {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε) (hεg : ε < g) (hδ : 0 < δ)
    (hδ1 : δ < 1) (d : ℕ) (hd : 1 ≤ d) :
    (Mval k n (c0K11 k / g) (eta11 k g ε d) δ : ℝ) * (c0K11 k / g) ≤
        D1K k * g * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 ∧
      (Mval k n (c0K11 k / g) (eta11 k g ε d) δ : ℝ) ≤ D2K k * g ^ 2 * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 := by sorry
end LindbladStructLearn.Mach.M11
