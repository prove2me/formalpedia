-- Prove2me | Theorems.hex_d0.hex_0f.Thm_LindbladTolerant_Testing_PHI_flagged_hybrid
-- name    : LindbladTolerant.Testing.PHI.flagged_hybrid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:30:35.141178+00:00
-- url     : https://prove2.me/theorems/d00f9a47-d0e6-52fe-81c8-f81b2b75261c
-- title:
--   Hybrid bound for Algorithm 1 run on two flagged preparations (Theorem 5.1, Eqs. (106)–(109))
-- statement:
--   This is the multilinear hybrid step in the finite-time comparison in the proof of Theorem 5.1.
--
--   Fix $k$, accuracies $\varepsilon_1,\varepsilon_2$ and a number of attempts $M$. Let $\delta$ be the accuracy of the copy estimator used by Algorithm 1, let $N(\delta)$ be the number of copies that estimator consumes, and assume $N(\delta)\le R$, where $R$ is the number of retained successes.
--
--   Let $B,B'$ be positive semidefinite operators on the system–reference space with $\operatorname{Tr}B\le1$ and $\operatorname{Tr}B'\le1$. Run Algorithm 1 on the flagged preparation with success block $B$. Each of the $M$ attempts independently succeeds with probability $p=\operatorname{Tr}B$. Conditional on the flags, the successful outputs are independent copies of $\sigma_B=B/p$, with $\sigma_B=0$ when $p=0$. These copies are fed to the post-processing (counting rule and copy estimator). Let
--
--   $$P(B)=\sum_{f\in\{0,1\}^M}\prod_{j}p^{f_j}(1-p)^{1-f_j}\;D_f(\sigma_B,b)$$
--
--   be the probability of output $b$, where $D_f$ is the exact post-processing probability for flag string $f$. Then
--
--   $$|P(B)-P(B')|\le M\,\|B-B'\|_1 .$$
--
--   The whole experiment equals one measurement, with outcome probabilities in $[0,1]$, applied to $M$ independent copies of the flagged state $\Omega_B=(1-\operatorname{Tr}B)\,|\mathrm{fail}\rangle\langle\mathrm{fail}|\oplus B$. This probability is multilinear in the $M$ attempt states. Replacing one attempt state at a time changes it by at most $\tfrac12\|\Omega_B-\Omega_{B'}\|_1\le\|B-B'\|_1$, and telescoping over the $M$ attempts gives the bound. This is the step from (106) to (109) that compares the actual preparation $B=\Pi J(e^{t\mathcal L})\Pi$ with the ideal one $B'=t\,C$.
--
--   **Formalization Note** The flag distribution and post-processing are those of `algorithmProbability` (`flagsWeight`, `flagDecisionProbability`). The conditional state is written out as in `preparedConditional`. The hypothesis $N(\delta)\le R$ is `copyCount k (testAccuracy eps1 eps2) ≤ retainedCount k eps1 eps2`. The trace norm is `QAlgorithms.traceNorm`.
-- source:
--   Bao–Cai–Shang, Optimal Tolerant Testing of Lindbladian Dissipation, STOC 2027 #238, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/238.pdf, proof of Theorem 5.1, p.28, Eqs. (106)-(109) (Algorithm 1, p.26)

import Definitions.hex_69.hex_6f.Def_LindbladTolerant_Testing_algorithm

set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix

theorem LindbladTolerant.Testing.PHI.flagged_hybrid {n : ℕ} (k : ℕ) (eps1 eps2 : ℝ) (M : ℕ)
    (hN : LindbladTolerant.Testing.copyCount k (LindbladTolerant.Testing.testAccuracy eps1 eps2) ≤
      LindbladTolerant.Testing.retainedCount k eps1 eps2)
    (B B' : LindbladTolerant.Testing.Op
      (LindbladTolerant.Testing.Qubits n × LindbladTolerant.Testing.Qubits n))
    (hB : B.PosSemidef) (hB' : B'.PosSemidef) (h1 : B.trace.re ≤ 1) (h1' : B'.trace.re ≤ 1)
    (b : Bool) :
    |(∑ f : Fin M → Bool, LindbladTolerant.Testing.flagsWeight B.trace.re f *
        LindbladTolerant.Testing.flagDecisionProbability k eps1 eps2
          (if 0 < B.trace.re then ((B.trace.re : ℂ)⁻¹ • B) else 0) f b) -
      (∑ f : Fin M → Bool, LindbladTolerant.Testing.flagsWeight B'.trace.re f *
        LindbladTolerant.Testing.flagDecisionProbability k eps1 eps2
          (if 0 < B'.trace.re then ((B'.trace.re : ℂ)⁻¹ • B') else 0) f b)| ≤
      (M : ℝ) * QAlgorithms.traceNorm (B - B') := by sorry
