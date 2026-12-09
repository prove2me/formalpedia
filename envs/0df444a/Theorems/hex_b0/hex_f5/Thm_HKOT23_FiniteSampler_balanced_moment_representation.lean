-- Prove2me | Theorems.hex_b0.hex_f5.Thm_HKOT23_FiniteSampler_balanced_moment_representation
-- name    : HKOT23.FiniteSampler.balanced_moment_representation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:05.83029+00:00
-- url     : https://prove2.me/theorems/b0f5bf63-b7ef-540b-9b72-31a54e175110
-- title:
--   Continuous unitary representation of the balanced moment matrices
-- statement:
--   Paired tensor moments of a unitary form a continuous group homomorphism to a unitary group.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Mathlib
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Kronecker
open HKOT23

open Classical in
theorem HKOT23.FiniteSampler.balanced_moment_representation (d k : ℕ) :
    ∃ T : (Matrix.unitaryGroup (Fin d) ℂ) →*
         Matrix.unitaryGroup (MomentIndex d k) ℂ,
      Continuous T ∧ ∀ U, (T U).val = tpeMomentMatrix (k:=k) U.val := by sorry
