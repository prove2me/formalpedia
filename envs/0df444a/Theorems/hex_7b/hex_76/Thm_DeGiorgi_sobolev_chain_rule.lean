-- Prove2me | Theorems.hex_7b.hex_76.Thm_DeGiorgi_sobolev_chain_rule
-- name    : DeGiorgi.sobolev_chain_rule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:53:42.212148+00:00
-- url     : https://prove2.me/theorems/7b764ebd-ec4a-537b-9d36-60f02c9dc6f6
-- title:
--   De Giorgi: sobolev chain rule
-- statement:
--   The De Giorgi construction uses the sobolev chain rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevChainRule.lean#L860-L943
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevChainRule.lean#L860-L943

import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Manifold
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 400000

theorem DeGiorgi.sobolev_chain_rule
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {g : E → ℝ} {i : Fin d}
    (hwd : HasWeakPartialDeriv' (d := d) i g u Ω)
    (hu : MemW1p 2 u Ω)
    (hg_Lp : MemLp g 2 (volume.restrict Ω))
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv' (d := d) i (fun x => deriv Φ (u x) * g x) (fun x => Φ (u x)) Ω := by sorry
