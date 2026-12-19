-- Prove2me | Theorems.hex_ce.hex_ab.Thm_Gram_Optimal_unique
-- name    : Gram.Optimal.unique
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:49:33.166609+00:00
-- url     : https://prove2.me/theorems/ceab6190-0dc5-52b1-928b-d2d82b1bdd27
-- title:
--   Theorem 1. Uniqueness of the extremal data
-- statement:
--   Fix $k\ge2$ and the same diagonal second moment $l$ in a fixed eigenbasis. Suppose two finite laws $X,Y$ satisfy the optimality package with coefficients $b,d$ and values $L,M$, respectively. Then
--   $$
--   L=M,\qquad b=d,\qquad \mathbb E X^{\otimes 2k}=\mathbb E Y^{\otimes 2k}.
--   $$
--   This identifies the common tensor and ellipsoid even when the two laws have different supports.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Theorem 1, p. 2 and Section 5, p. 4

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
open Gram

theorem Gram.Optimal.unique {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    {k : ℕ} {l b d : I → ℝ} {p : S → ℝ} {X : S → I → ℝ}
    {q : T → ℝ} {Y : T → I → ℝ} {L M : ℝ} (hk : 2 ≤ k)
    (h : Optimal k l b L p X) (g : Optimal k l d M q Y) :
    L = M ∧ b = d ∧ moment (2*k) p X = moment (2*k) q Y := by sorry
