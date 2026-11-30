-- Prove2me | Theorems.hex_d2.hex_ff.Thm_exists_enet_subset_from_half
-- name    : exists_enet_subset_from_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:07.964567+00:00
-- url     : https://prove2.me/theorems/d2ffad83-087d-5325-8cbd-9782489ded58
-- title:
--   exists enet subset from half: exists enet subset from half
-- statement:
--   An eps-net inside s can be constructed from an (eps/2)-net by projecting points to s.
--       For any (eps/2)-net t (possibly outside s), we project each point x ∈ t to some
--       representative f(x) ∈ s ∩ closedBall(x, eps/2). The image f(t) is an eps-net for s
--       contained in s (by triangle inequality: eps/2 + eps/2 = eps), with |f(t)| ≤ |t|.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L208-L254
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L208-L254

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped BigOperators
open Classical
variable {A : Type*} [PseudoMetricSpace A]

theorem exists_enet_subset_from_half {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) (hsne : s.Nonempty) :
    ∃ t : Finset A, IsENet t eps s ∧ (t : Set A) ⊆ s ∧
      (t.card : WithTop ℕ) ≤ coveringNumber (eps / 2) s := by sorry
