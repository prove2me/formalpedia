-- Prove2me | Theorems.hex_a6.hex_7e.Thm_QaryBPQM_lemma_9
-- name    : QaryBPQM.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:54.915674+00:00
-- url     : https://prove2.me/theorems/a67e26f1-9bd9-563a-8a98-f81b3be2b182
-- title:
--   Lemma 9 — pretty-good-measurement error of a symmetric PSC
-- statement:
--   Let $q\ge2$ and let $W:u\mapsto|\psi_u\rangle\langle\psi_u|$ be a symmetric $q$-ary PSC with eigen list $\lambda$. For the uniform input distribution, the error probability of the pretty good measurement $M_j=\frac1q\bar\rho^{-1/2}\rho_j\bar\rho^{-1/2}$ (inverse on the support of $\bar\rho$) is
--   $$P_{\mathrm{err}}(W)=1-\Big(\frac1q\sum_{u\in[q]}\sqrt{\lambda_u}\Big)^2 .$$
--
--   Since the pretty good measurement is optimal for geometrically uniform states (Eldar–Forney), this is the minimum symbol error probability, and it is the quantity tracked by density evolution.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
--   - reading: "the probability of error P_err(W) for distinguishing the states optimally using pretty good measurement" → the closed form of the error probability of the pretty good measurement of Section II-E; reason: the optimality of the PGM for geometrically uniform states is quoted from Eldar–Forney [17] and not proved in the paper; the paper's own claim (proof, Appendix D-A) is the closed form of the PGM error
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 9 (PDF pp. 2–3; proof Appendix D-A, PDF pp. 11–12)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 9 (PDF pp. 2–3; proof Appendix D-A, PDF pp. 11–12): for a symmetric q-ary
PSC with eigen list `λ` and uniform input, the error probability of the pretty good measurement is
`P_err(W) = 1 − ((1/q) Σ_{u ∈ [q]} √λ_u)²`. -/
theorem lemma_9 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) :
    pgmErr (pureChan ψ) = 1 - ((1 / (q : ℝ)) * ∑ u : ZMod q, Real.sqrt (lam u)) ^ 2 := by sorry

end QaryBPQM
