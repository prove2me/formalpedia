-- Prove2me | Theorems.hex_7e.hex_91.Thm_WSSRobust_lemma_29
-- name    : WSSRobust.lemma_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:47:31.306036+00:00
-- url     : https://prove2.me/theorems/7e9177ad-5c64-55c1-9c25-4ade27cd515e
-- title:
--   Lemma 29 (Lipschitz constant of outcome observables): $\|O_f\|_L\le\Delta(f)$
-- statement:
--   For every real function $f$ on partitions of $n$ with at most $d$ parts, $\|O_f\|_L\le\Delta(f)$ (eq. (39)). In particular $\|O_f\|_L\le1/n$ for $f(\lambda)=\lambda_k/n$ and for $f(\lambda)=\tfrac12\|\lambda/n-q\|_1$, $q\in\mathbb R^d$.
--
--   Differences from the source: none.
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 29, p. 16

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Lemma 29 (Lipschitz constant of outcome observables), arXiv:2610.03582v3, p. 16, eq. (39).
For every real function `f` on partitions of `n` with at most `d` parts, `‖O_f‖_L ≤ ∆(f)`; in
particular `‖O_f‖_L ≤ 1/n` for `f(λ) = λ_k/n` and for `f(λ) = ½‖λ/n − q‖₁`, `q ∈ ℝ^d`. -/
theorem lemma_29 {d n : ℕ} :
    (∀ f : Partition d n → ℝ, lipschitzNorm (outcomeObservable f) ≤ oneBoxVariation f) ∧
    (∀ k : Fin d,
      lipschitzNorm (outcomeObservable (fun lam : Partition d n => estimate lam k)) ≤ 1 / (n : ℝ)) ∧
    (∀ q : Fin d → ℝ,
      lipschitzNorm (outcomeObservable (fun lam : Partition d n => loss q lam)) ≤ 1 / (n : ℝ)) := by sorry

end WSSRobust
