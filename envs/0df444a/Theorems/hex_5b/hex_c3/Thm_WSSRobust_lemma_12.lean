-- Prove2me | Theorems.hex_5b.hex_c3.Thm_WSSRobust_lemma_12
-- name    : WSSRobust.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:40.102367+00:00
-- url     : https://prove2.me/theorems/5bc34c4e-ea50-5f0c-b7b1-2f27acb23f01
-- title:
--   Lemma 12 (one-box variation of $\lambda_k/n$ and $\tfrac12\|\lambda/n-q\|_1$ is at most $1/n$) (corrected: equality in (i) needs $n\ge2$ and $d\ge2$)
-- statement:
--   (i) For $f(\lambda)=\lambda_k/n$ and every $k\in[d]$, $\Delta(f)\le1/n$. Equality $\Delta(f)=1/n$ holds whenever $n\ge k$, $n\ge2$ and $d\ge2$.
--
--   (ii) For $f(\lambda)=\tfrac12\|\lambda/n-q\|_1$ with any fixed $q\in\mathbb R^d$, $\Delta(f)\le1/n$.
--
--   Differences from the source:
--   - correction: (i) equality ∆(λ_k/n) = 1/n whenever n ≥ k → equality whenever n ≥ k, n ≥ 2 and d ≥ 2; reason: false as printed: for k = 1, n = 1 (µ = ∅, add(∅) = {1}) and for d = 1 (only the partition (n)) no µ has two addable rows, so ∆ = 0 ≠ 1/n; the proof's witness µ = (n−1) for k = 1 needs a second addable row, i.e. n ≥ 2 and d ≥ 2; for k ≥ 2 the added conditions follow from n ≥ k and k ≤ d, so only the two counterexample families are excluded (DISPROOF.md)
--   - encoding: indices k ∈ [d], rows 1..d, p_1, p_d → Fin d (0-based): Lean index k is the paper's k+1, index 0 is p_1; reason: relabeling
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 12, p. 11

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Lemma 12 (One-box variation of the two functions we use), arXiv:2610.03582v3, p. 11
(corrected: equality in (i) needs `n ≥ 2` and `d ≥ 2`).
(i) For `f(λ) = λ_k/n`, `∆(f) ≤ 1/n`; with equality whenever `n ≥ k`, `n ≥ 2` and `d ≥ 2`
(Lean's row `k : Fin d` is the paper's row `k + 1`, so `n ≥ k` reads `k + 1 ≤ n`).
(ii) For `f(λ) = ½‖λ/n − q‖₁` with any fixed `q ∈ ℝ^d`, `∆(f) ≤ 1/n`. -/
theorem lemma_12 {d n : ℕ} :
    (∀ k : Fin d, oneBoxVariation (fun lam : Partition d n => estimate lam k) ≤ 1 / (n : ℝ)) ∧
    (∀ k : Fin d, k.val + 1 ≤ n → 2 ≤ n → 2 ≤ d →
      oneBoxVariation (fun lam : Partition d n => estimate lam k) = 1 / (n : ℝ)) ∧
    (∀ q : Fin d → ℝ, oneBoxVariation (fun lam : Partition d n => loss q lam) ≤ 1 / (n : ℝ)) := by sorry

end WSSRobust
