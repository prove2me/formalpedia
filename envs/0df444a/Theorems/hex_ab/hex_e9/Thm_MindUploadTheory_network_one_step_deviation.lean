-- Prove2me | Theorems.hex_ab.hex_e9.Thm_MindUploadTheory_network_one_step_deviation
-- name    : MindUploadTheory.network_one_step_deviation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:24:53.619318+00:00
-- url     : https://prove2.me/theorems/abe9f3f1-fee7-5cca-9596-e711366c80e9
-- title:
--   One-step error of a recurrent network with perturbed weights
-- statement:
--   Consider a network of $n$ units with activation $\sigma : \mathbb{R}\to\mathbb{R}$ that is 1-Lipschitz, $|\sigma(a)-\sigma(c)| \le |a-c|$. Let $W, W' \in \mathbb{R}^{n\times n}$ be the original and perturbed weights with $|W'_{ij}-W_{ij}| \le \varepsilon$, let $x, x' \in \mathbb{R}^n$ be the original and perturbed states with $|x_j| \le B$ and $|x'_j-x_j| \le d$, let $b \in \mathbb{R}^n$ be a bias vector, and suppose $\sum_j |W'_{ij}| \le L$ for every row $i$. Then for every unit $i$,
--
--   $$\Bigl|\sigma\Bigl(\sum_{j} W'_{ij}x'_j + b_i\Bigr) - \sigma\Bigl(\sum_{j} W_{ij}x_j + b_i\Bigr)\Bigr| \le L\,d + n\,\varepsilon\,B .$$
--
--   In the structure pillar of the mind-upload.com program this is the per-step bound that connects connectivity errors to functional errors; combined with a scalar comparison lemma it bounds the error over a finite horizon.
--
--   **Formalization Note** Units are indexed by `Fin n` and the factor $n$ is the cast `(n : ℝ)`.
-- source:
--   mind-upload.com, Theoretical Research project page, section 'A formal program for theoretical mind uploading', item T7, https://mind-upload.com/projects/theory/#formal-t7 .

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace MindUploadTheory
theorem network_one_step_deviation (n : Nat) (σ : ℝ → ℝ)
    (hσ : ∀ a c : ℝ, |σ a - σ c| ≤ |a - c|)
    (W W' : Fin n → Fin n → ℝ) (bias x x' : Fin n → ℝ) (ε B d L : ℝ)
    (hW : ∀ i j, |W' i j - W i j| ≤ ε) (hx : ∀ j, |x j| ≤ B)
    (hd : ∀ j, |x' j - x j| ≤ d) (hL : ∀ i, ∑ j, |W' i j| ≤ L) (i : Fin n) :
    |σ (∑ j, W' i j * x' j + bias i) - σ (∑ j, W i j * x j + bias i)| ≤
      L * d + (n : ℝ) * ε * B := by sorry
end MindUploadTheory
