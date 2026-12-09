-- Prove2me | Theorems.hex_a7.hex_84.Thm_HKOT23_FiniteSampler_balanced_moment_operator_norm_lipschitz
-- name    : HKOT23.FiniteSampler.balanced_moment_operator_norm_lipschitz
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:21:50.36821+00:00
-- url     : https://prove2.me/theorems/a7846b74-9d63-5394-b8d2-608b8a119330
-- title:
--   Lipschitz bound for the balanced HKOT moment operator
-- statement:
--   For contractions, the difference between the paired moment matrices of order k plus one is bounded by twice that order times the original Euclidean operator norm difference.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Mathlib
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Kronecker
open HKOT23

open Classical in
theorem HKOT23.FiniteSampler.balanced_moment_operator_norm_lipschitz (d k : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖tpeMomentMatrix (k:=k) A - tpeMomentMatrix (k:=k) B‖ ≤ 2*(k+1:ℕ)*‖A-B‖ := by sorry
