-- Prove2me | Theorems.hex_60.hex_15.Thm_Family088_sharp_factor_cap
-- name    : Family088.sharp_factor_cap
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-16T01:16:48.742342+00:00
-- url     : https://prove2.me/theorems/6015d86b-35c0-555a-b6d8-c7aaeb0a9432
-- title:
--   The sharp factor cap for optimal simplex products
-- statement:
--   Let $c_d=(d+1)d^d/d!$ for a natural number $d\ge2$, assigning weight zero to $0$ and $1$. A list is admissible if each entry is at least two. Its score is the product of the weights of its entries. An optimal list is admissible and has greatest score among all admissible lists with the same sum, with ties allowed.
--
--   For every $d\ge20$, the balanced split strictly improves the score of the single factor,
--   $$c_d<c_{\lfloor d/2\rfloor}\,c_{\lceil d/2\rceil}.$$
--   The singleton $[19]$ is optimal. For any natural number $D$, all entries in all optimal lists are at most $D$ if and only if $D\ge19$. This includes the empty list of sum zero and score one. Sum one has no admissible list.
--
--   This result concerns the discrete simplex-product model. The factor exclusion comes from the [written proof, §2](https://github.com/queelius/openai-math-counterexamples/blob/29e03e88cfbf8e66f8c7fdface7ac95866c31050/rows/088/growth/PROOF.md). The sharpness witness uses the [optimizer certificate](https://github.com/piiiico/openai-math-counterexamples/pull/38). Alexander Richard Towell with substantial assistance from OpenAI Codex.
-- source:
--   Alexander Richard Towell, Family 088, https://zenodo.org/records/25084954 (v1.4.0). Growth proof §2, inequality (S) and exclusion, https://github.com/queelius/openai-math-counterexamples/blob/29e03e88cfbf8e66f8c7fdface7ac95866c31050/rows/088/growth/PROOF.md . The sharpness witness at 19 uses the optimizer certificate of https://github.com/piiiico/openai-math-counterexamples/pull/38 and the unrestricted maximum in https://github.com/piiiico/openai-math-counterexamples/pull/100 . OpenAI Codex assisted.

import Mathlib

theorem Family088.sharp_factor_cap :
    let w : ℕ → ℚ := fun d =>
      if 2 ≤ d then ((d + 1) * d ^ d : ℕ) / (Nat.factorial d : ℚ) else 0
    let optimal := fun parts : List ℕ =>
      (∀ d ∈ parts, 2 ≤ d) ∧ IsGreatest
        {v : ℚ | ∃ xs : List ℕ, xs.sum = parts.sum ∧
          (∀ d ∈ xs, 2 ≤ d) ∧ (xs.map w).prod = v}
        ((parts.map w).prod)
    (∀ d : ℕ, 20 ≤ d → w d < w (d / 2) * w (d - d / 2)) ∧
    optimal [19] ∧
    (∀ D : ℕ, (∀ parts : List ℕ, optimal parts → ∀ d ∈ parts, d ≤ D) ↔ 19 ≤ D) := by sorry
