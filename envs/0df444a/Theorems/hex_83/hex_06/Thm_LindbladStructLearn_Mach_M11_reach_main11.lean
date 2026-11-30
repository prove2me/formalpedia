-- Prove2me | Theorems.hex_83.hex_06.Thm_LindbladStructLearn_Mach_M11_reach_main11
-- name    : LindbladStructLearn.Mach.M11.reach_main11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:56:16.026263+00:00
-- url     : https://prove2.me/theorems/83062e50-04b1-4ed8-a9a6-903c3de873a4
-- title:
--   Theorem 1.1, termination, work and evolution times in the main case
-- statement:
--   Under the parameter conditions of Theorem 1.1 with $0<\varepsilon<g$ and $d\ge1$, and for any oracle evolution, every state $s$ reachable by `prog11 k` on input $(n,d,g,\varepsilon,\delta)$ within a work budget $N\ge N_{\mathrm{tot}}$ is halted, has used work at most $N_{\mathrm{tot}}(k,n,d,g,\varepsilon,\delta,C_r)$, and its list of evolution times is
--   $$s.\mathrm{durations}=\underbrace{(t,t,\dots,t)}_{M\text{ times}},\qquad t=c_0/g,\ M=M(k,n,t,\eta_{11},\delta),$$
--   i.e. all experiments use the same evolution time $t$, and there are exactly $M$ of them (all in Phase I).
--
--   These are the deterministic guarantees (running time and evolution-time budget) of Theorem 1.1 in the main case.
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
theorem reach_main11 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (d : ℕ) (hd : 1 ≤ d) (evo : ℝ → Super (Qubits n) (Qubits n))
    (h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr)
    (N : ℕ) (hNt : Ntot11 k n d g ε δ Cr ≤ N) (s : MState) (hs : Reach (prog11 k) n evo N (goalInput n d g ε δ) s) :
    Halted s ∧ s.work ≤ Ntot11 k n d g ε δ Cr ∧
      s.durations = List.replicate (Mval k n (c0K11 k / g) (eta11 k g ε d) δ) (c0K11 k / g) := by sorry
end LindbladStructLearn.Mach.M11
