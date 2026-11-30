-- Prove2me | Theorems.hex_c4.hex_4a.Thm_LindbladStructLearn_Mach_M11_prob_main11
-- name    : LindbladStructLearn.Mach.M11.prob_main11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:54:43.873052+00:00
-- url     : https://prove2.me/theorems/c44a28d5-737f-4021-8fdc-3b9b4bed66e6
-- title:
--   Theorem 1.1, success probability in the main case
-- statement:
--   Let $1\le n$, $1\le k$, $0<\varepsilon<g$, $0<\delta<1$, $d\ge1$, and let $\lambda$ be the parameters of a $k$-local Lindbladian $\mathcal L_\lambda$ with $\|\lambda\|_{B1}\le g$ that is $\varepsilon/(100\cdot16^k)$-close to a degree-$d$ Lindbladian. If the per-round cost is bounded by $C_r$ and the work budget satisfies $N\ge N_{\mathrm{tot}}(k,n,d,g,\varepsilon,\delta,C_r)$, then the program `prog11 k`, run on input $(n,d,g,\varepsilon,\delta)$ with oracle access to the evolution $\tau\mapsto e^{\tau\mathcal L_\lambda}$, halts with an output $\widehat\lambda$ satisfying
--   $$\|\widehat\lambda-\lambda\|_{B1}\le\varepsilon\quad\text{and}\quad|\widehat\lambda_Q-\lambda_Q|\le\varepsilon\ \text{for all }Q$$
--   with probability at least $1-\delta$.
--
--   This is the probabilistic half of Theorem 1.1 in the case $\varepsilon<g$, $d\ge1$. The proof combines the accuracy guarantee of Phase I with `rounds_prob11` for the $T$ refinement rounds and a union bound over the failure events.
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
open Classical in
theorem prob_main11 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam)
    (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr)
    (N : ℕ) (hNt : Ntot11 k n d g ε δ Cr ≤ N) :
    1 - ENNReal.ofReal δ ≤ mass (prog11 k) n (fun τ => evolution (lindbladSuper lam) τ) N
      (goalInput n d g ε δ) (fun s => Halted s ∧ b1Norm (decodeLindblad n k s - lam) ≤ ε ∧
        ∀ Q : Pauli n × Pauli n, ‖decodeLindblad n k s Q - lam Q‖ ≤ ε) := by sorry
end LindbladStructLearn.Mach.M11
