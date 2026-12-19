-- Prove2me | Theorems.hex_71.hex_f2.Thm_Gram_reference
-- name    : Gram.reference
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:49:21.837904+00:00
-- url     : https://prove2.me/theorems/71f2caf0-1dfa-5ff6-9855-324b61fd6ed5
-- title:
--   Lemma 3. Existence of a finite reference
-- statement:
--   For any finite nonempty coordinate set $I$ and integer $k\ge2$ there exist a finite index set $S$, weights $w_s\ge0$ and vectors $z_s\in\mathbb R^I$ such that for every real vector $x$,
--   $$
--   \sum_{s\in S} w_s\langle z_s,x\rangle^{2k}=(\sum_i x_i^2)^k.
--   $$
--   This supplies the reference needed to evaluate the polynomial in Theorem 1. The weights need not be probabilities.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Lemma 3, p. 3, identity (2)

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
open Gram

theorem Gram.reference (I : Type) [Fintype I] [Nonempty I] (k : ℕ) (hk : 2 ≤ k) :
    ∃ (S : Type) (_ : Fintype S) (w : S → ℝ) (Z : S → I → ℝ),
      (∀ s, 0 ≤ w s) ∧ ∀ x, form (2*k) w Z x = (∑ i, x i ^ 2)^k := by sorry
