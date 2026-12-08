-- Prove2me | Theorems.hex_75.hex_f6.Thm_Prove2MeNormalizedNordhausGaddum_square_root_gap
-- name    : Prove2MeNormalizedNordhausGaddum.square_root_gap
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:56.663499+00:00
-- url     : https://prove2.me/theorems/75f655a4-052b-5eda-8b6c-34a4d814516d
-- title:
--   Uniform inverse-square-root gap
-- statement:
--   There exists an absolute real constant c > 0 such that for every n ≥ 3 and every simple n-vertex graph G, the sum of its second-smallest normalized Laplacian eigenvalue and that of its complement is at most 2 − c/√n. [Original source](https://arxiv.org/html/2606.12751v1#S4.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/normalized-nordhaus-gaddum/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/normalized-nordhaus-gaddum/REVIEW.md)
-- source:
--   Kempton, Zaitzeff and Muthuprakash, arXiv:2606.12751v1, Conjecture 2, https://arxiv.org/html/2606.12751v1#S4.SS2

import Definitions.hex_61.hex_0e.Def_Prove2MeNormalizedNordhausGaddum

open Prove2MeNormalizedNordhausGaddum

open scoped BigOperators

theorem Prove2MeNormalizedNordhausGaddum.square_root_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n)),
    connectivity (by omega : 2 ≤ n) G + connectivity (by omega : 2 ≤ n) Gᶜ ≤
      2 - c / Real.sqrt n := by sorry
