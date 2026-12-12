-- Prove2me | Theorems.hex_b9.hex_c9.Thm_CubicAmplitude_amplitude_grid
-- name    : CubicAmplitude.amplitude_grid
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:35:21.387268+00:00
-- url     : https://prove2.me/theorems/b9c9bf6d-b18f-5835-b621-51d5f4706049
-- title:
--   Amplitude counts in a product grid of two zero-sum triples
-- statement:
--   Let $v,winmathbb R^3$ each have coordinate sum zero and squared norms $6s$ and $6t$, respectively, with $s,tge0$. Form the nine products $v_iw_j$, counted by their indices. Then at least four have magnitude at least $sqrt{st}$, at least three have magnitude at least $sqrt{3st}$, and at least one has magnitude at least $3sqrt{st}$.
--
--   This is the real three-by-three grid lemma in *Cubic waves at random unit frequencies*, Lean handoff C1. The moments that motivate it arise from classical cubic periods. [Berndt and Evans, *Sums of Gauss, Jacobi, and Jacobsthal*, Theorem 3.6](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=11)
-- source:
--   Cubic waves at random unit frequencies, deterministic three-by-three amplitude grid (Lean handoff C1). Background on cubic periods: Berndt and Evans, Theorem 3.6, https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=11

import Mathlib
open scoped BigOperators
open Finset

theorem CubicAmplitude.amplitude_grid (v w : Fin 3 → ℝ) (s t : ℝ) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hvs : ∑ i, v i = 0) (hws : ∑ i, w i = 0)
    (hvq : ∑ i, v i ^ 2 = 6 * s) (hwq : ∑ i, w i ^ 2 = 6 * t) :
    4 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => Real.sqrt (s * t) ≤ |v ij.1 * w ij.2|)).card ∧
    3 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => Real.sqrt (3 * (s * t)) ≤ |v ij.1 * w ij.2|)).card ∧
    1 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => 3 * Real.sqrt (s * t) ≤ |v ij.1 * w ij.2|)).card := by sorry
