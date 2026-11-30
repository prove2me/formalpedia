-- Prove2me | Theorems.hex_9a.hex_17.Thm_NullCone_EqualRank_equal_rank_cutoffs
-- name    : NullCone.EqualRank.equal_rank_cutoffs
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:25:20.81926+00:00
-- url     : https://prove2.me/theorems/9a175de5-ff32-47d5-8fff-c97425d2d206
-- title:
--   Five different closure limits at identical area-band ranks
-- statement:
--   Let $A$ and $B$ be the finite sets of labels retained in the two area bands of the signed swap model. Write $Z(A,B)$ for its signed amplitude, $w$ for the common real weight, and $z$ for the relative complex phase factor. For every such pair of finite sets,
--   $$
--   2Z(A,B)=w(1-\operatorname{Re}z)\bigl(4|A\cap B|-|A|-|B|\bigr).
--   $$
--
--   There are five explicit pairs of increasing cutoffs. At each stage $n\geq1$, each band in every pair contains exactly $6n$ labels. Each sequence eventually contains every label in both bands. In the order aligned, positive, zero, negative and opposed, their amplitudes are
--   $$
--   w(1-\operatorname{Re}z)\,(6n,\;2,\;0,\;-2,\;-2n).
--   $$
--
--   For the model parameters $w=e^{-3}$ and $z=e^{i}$, the common factor is positive. Thus even identical ranks and Gaussian mass at every stage permit five different limits.
-- source:
--   Equal-rank cutoff supplement to SHIN09 Phase 2, finite contraction and cutoff table. Lean statements twiceAmplitude_eq, same_rank, exhaustions and five_values, lines 47–124. https://github.com/thunder-detector/null-cone-quantum-gravity-verification/blob/7b9a10536258715ca3032a1eabc710600aca3c2a/phase2/supplements/equal_rank/EqualRank.lean#L47-L124

import Definitions.hex_1a.hex_cf.Def_NullConeEqualRankModel
open NullCone.EqualRank
universe u

theorem NullCone.EqualRank.equal_rank_cutoffs :
    (∀ {ι : Type u} [DecidableEq ι] (w : ℝ) (z : ℂ) (a b : Finset ι),
      twiceAmplitude w z a b =
        w * (1 - z.re) * (4 * ((a ∩ b).card : ℝ) - a.card - b.card)) ∧
    (∀ (r : Route) (k : ℕ),
      (firstBand k).card = 6 * (k + 1) ∧ (secondBand r k).card = 6 * (k + 1)) ∧
    (∀ r : Route, Monotone firstBand ∧ Monotone (secondBand r) ∧
      ∀ i, ∃ k, i ∈ firstBand k ∧ i ∈ secondBand r k) ∧
    (∀ (w : ℝ) (z : ℂ) (r : Route) (k : ℕ),
      twiceAmplitude w z (firstBand k) (secondBand r k) =
        2 * w * (1 - z.re) * (value r k : ℝ)) := by sorry
