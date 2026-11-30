-- Prove2me | Theorems.hex_a2.hex_be.Thm_ThreeSumFuture_paired_support_positive_potential
-- name    : ThreeSumFuture.paired_support_positive_potential
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:43:19.888496+00:00
-- url     : https://prove2.me/theorems/a2be3f1c-f000-5671-b1aa-45111597980d
-- title:
--   A quantitative bound on 3SUM group support from a nonzero paired potential
-- statement:
--   Let s distinct physical modes have representatives among the pair records of a group. Suppose two feature maps on these modes are each injective over a field of p elements, and every ordered k-tuple independent under both feature maps contributes positive integer weight. The sum of weights over all ordered k-tuples of records is at least the product, for j from 0 through k−1, of max(s−2p^j,0). This bounds the number of exceptional groups even when the paired potential is positive.
-- source:
--   Counting extension of the simultaneous independence argument in ThreeSum.TernaryPairedSupport.exists_joint_independent. Base construction by c0ldzy17, with the weighted-cache version by Jionghan Wang. See https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/ThreeSum/TernaryPairedSupport.lean .

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open scoped BigOperators

set_option maxHeartbeats 1200000

theorem ThreeSumFuture.paired_support_positive_potential {F V W S P : Type} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Fintype S] [Fintype P] (rep : S ↪ P) (f : S → V) (g : S → W)
    (hf : Function.Injective f) (hg : Function.Injective g) (k : ℕ)
    (weight : (Fin k → P) → ℕ)
    (hpos : ∀ e : Fin k → S, LinearIndependent F (f ∘ e) →
      LinearIndependent F (g ∘ e) → 0 < weight (rep ∘ e)) :
    (∏ j ∈ Finset.range k, (Fintype.card S - 2 * Fintype.card F ^ j)) ≤
      ∑ e : Fin k → P, weight e := by sorry
