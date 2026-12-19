-- Prove2me | Theorems.hex_a7.hex_b5.Thm_Gram_Optimal_tensor_sharp
-- name    : Gram.Optimal.tensor_sharp
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:49:56.692988+00:00
-- url     : https://prove2.me/theorems/a7b55a10-e66d-5dad-b525-9eaeedb465e3
-- title:
--   Theorem 1. Optimal tensor coefficient
-- statement:
--   Fix $k\ge2$ and an optimizer with diagonal second moment $l$, energy $L$ and top moment tensor $T$. Suppose $l_i,l_j>0$ for distinct indices $i,j$. For a real $C$, the inequality
--   $$
--   C\,\|\mathbb E Y^{\otimes 2k}-T\|_F^2\le E_k(Y)-L
--   $$
--   holds for all finite laws $Y$ with that second moment if and only if $C\le1$. The two positive eigenvalues may coincide.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Theorem 1 and Section 5, tensor coefficient, p. 4

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
open Gram
open Finset
variable {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {l b : I → ℝ}
    {p : S → ℝ} {X : S → I → ℝ} {L : ℝ}

theorem Gram.Optimal.tensor_sharp (hk : 2 ≤ k) (h : Optimal k l b L p X)
    {i j : I} (hne : i ≠ j) (hi : 0 < l i) (hj : 0 < l j) (C : ℝ) :
    (∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), Fits l q Y →
      C * gap (2*k) q Y p X ≤ energy (2*k) q Y - L) ↔ C ≤ 1 := by sorry
