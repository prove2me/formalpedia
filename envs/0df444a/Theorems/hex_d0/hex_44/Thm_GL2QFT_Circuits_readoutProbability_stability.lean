-- Prove2me | Theorems.hex_d0.hex_44.Thm_GL2QFT_Circuits_readoutProbability_stability
-- name    : GL2QFT.Circuits.readoutProbability_stability
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T16:44:54.006865+00:00
-- url     : https://prove2.me/theorems/d044933b-31cc-5249-80cf-62399cfa780f
-- title:
--   Stability of a decoded measurement event under state-vector error
-- statement:
--   Let $K$ be a finite computational basis and $r:K\to A$ an arbitrary finite classical readout. For vectors $v,z\in\mathbb C^K$ of Euclidean norm at most one, the difference between their squared masses on the event $r(k)\ne a$ satisfies
--   $$\left|\sum_{r(k)\ne a}|v_k|^2-\sum_{r(k)\ne a}|z_k|^2\right|\le2\,\|v-z\|_2.$$
--   In particular, one vector approximation controls every classical answer event with the same error bound.
-- source:
--   Elementary coordinate-projection estimate for the Born-rule probability, applied to this mission’s badMass. Ronald de Wolf, Quantum Computing: Lecture Notes, §§2.1–2.2 (measurement and tensor products), https://arxiv.org/abs/1907.09415.

import Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling ShorCleanSemanticsRL ShorCleanCodesRL

theorem GL2QFT.Circuits.readoutProbability_stability
    {K A : Type} [Fintype K] [Fintype A] (read : K → A) (answer : A)
    (v z : EuclideanSpace ℂ K) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    |badMass read answer v - badMass read answer z| ≤ 2 * ‖v - z‖ := by sorry
