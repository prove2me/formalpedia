-- Prove2me | Theorems.hex_af.hex_d1.Thm_JuntaBounds_short_step
-- name    : JuntaBounds.short_step
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:34:17.492136+00:00
-- url     : https://prove2.me/theorems/afd17657-5742-5a77-bed8-118e05b5de70
-- title:
--   EXACT upper · Theorem 2.3 · Short-step overlap
-- statement:
--   Set $\phi=\arcsin\sqrt{\ell/k}$. Once both $\ell$ and $k-2\ell$ exceed fixed cutoffs, the sum of absolute coordinate products of the two normalized layer rows at biases $\sin^2 a,\sin^2 d$ is bounded below by an absolute positive constant whenever $\phi\le a\le d\le\pi/4$ and $d-a\le\sin(2\phi)/100$.
-- source:
--   An Intersection-Free Dual Adversary Upper Bound for Learning EXACTℓ Juntas (exact_proof-8.pdf), Theorem 2.3

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.short_step :
    ∃ (b : ℝ) (L : ℕ), 0 < b ∧ 0 < L ∧ ∀ k l : ℕ, L ≤ l → 2*l+L ≤ k →
      let φ := Real.arcsin (Real.sqrt ((l:ℝ)/k))
      ∀ a d : ℝ, φ ≤ a → a ≤ d → d ≤ Real.pi/4 →
        d-a ≤ Real.sin (2*φ)/100 → b ≤ overlap k l a d := by sorry
