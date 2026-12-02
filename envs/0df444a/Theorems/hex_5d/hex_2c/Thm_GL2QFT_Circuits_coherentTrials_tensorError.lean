-- Prove2me | Theorems.hex_5d.hex_2c.Thm_GL2QFT_Circuits_coherentTrials_tensorError
-- name    : GL2QFT.Circuits.coherentTrials_tensorError
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T17:14:50.892478+00:00
-- url     : https://prove2.me/theorems/5d2c77f0-3a80-52fe-ad3b-3736abf23b0a
-- title:
--   Error in tensor powers of an approximate finite quantum state
-- statement:
--   For a finite computational basis $K$, let $v,z\in\ell^2(K)$ satisfy $\|v\|_2\le1$ and $\|z\|_2\le2$. For every $M\ge0$,
--   $$\|v^{\otimes M}-z^{\otimes M}\|_2\le M2^M\|v-z\|_2.$$
--   The estimate allows an unnormalized comparison vector, as occurs when only the one-trial approximation guarantee is available. The case $M=0$ has zero error.
-- source:
--   Elementary tensor-product estimate proved by a hybrid argument in finite Hilbert space. For the tensor product model, see Ronald de Wolf, Quantum Computing: Lecture Notes, §§2.1–2.2 (measurement and tensor products), https://arxiv.org/abs/1907.09415.

import Definitions.hex_f1.hex_53.Def_GL2QFT_Circuits_TrialBatch
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling GL2QFT.Circuits.TrialBatch ShorCleanCodesRL ShorCleanSemanticsRL

theorem GL2QFT.Circuits.coherentTrials_tensorError
    {K : Type} [Fintype K] (M : ℕ) (v z : EuclideanSpace ℂ K)
    (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 2) :
    ‖tensorArray M v - tensorArray M z‖ ≤ (M : ℝ) * 2^M * ‖v-z‖ := by sorry
