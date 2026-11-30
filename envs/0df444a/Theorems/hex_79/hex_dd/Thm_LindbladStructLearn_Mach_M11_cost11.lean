-- Prove2me | Theorems.hex_79.hex_dd.Thm_LindbladStructLearn_Mach_M11_cost11
-- name    : LindbladStructLearn.Mach.M11.cost11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:58:09.029046+00:00
-- url     : https://prove2.me/theorems/79dd6aff-020d-4b44-b120-4c6fbe11d053
-- title:
--   Theorem 1.1, the work bound
-- statement:
--   For every $k\ge1$ there is a constant $C\ge1$ such that for all $n\ge1$, $0<\varepsilon<g$, $0<\delta<1$ and $d\ge1$ there is a per-round cost bound $C_r$ (bounding the cost of one Phase-II round for every admissible parameter record) with
--   $$N_{\mathrm{tot}}(k,n,d,g,\varepsilon,\delta,C_r)\le\Big\lceil C\Big(1+n^k\Big(\frac{gd}{\varepsilon}\Big)^2\,\ell\,\log\frac{2n\ell}{\delta}\Big)\Big\rceil,\qquad \ell=1+\max\{0,\log(g/\varepsilon)\}.$$
--
--   This is the running-time bound of Theorem 1.1: the total work is dominated by Phase I, which uses $O(n^k(gd/\varepsilon)^2\log(n\ell/\delta))$ shots, each costing $O(\ell)$ in the log-cost model.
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1
theorem cost11 (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ g ε δ : ℝ, ∀ d : ℕ, 1 ≤ d → 0 < ε → ε < g →
    0 < δ → δ < 1 → ∀ h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta,
    ∃ Cr : ℕ, (∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr) ∧
      Ntot11 k n d g ε δ Cr ≤ ⌈C * (1 + (n : ℝ) ^ k * (g * d / ε) ^ 2 * (1 + max 0 (Real.log (g / ε))) *
        Real.log (2 * n * (1 + max 0 (Real.log (g / ε))) / δ))⌉₊ := by sorry
end LindbladStructLearn.Mach.M11
