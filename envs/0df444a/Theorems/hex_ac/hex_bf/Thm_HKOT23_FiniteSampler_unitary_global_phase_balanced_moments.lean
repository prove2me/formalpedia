-- Prove2me | Theorems.hex_ac.hex_bf.Thm_HKOT23_FiniteSampler_unitary_global_phase_balanced_moments
-- name    : HKOT23.FiniteSampler.unitary_global_phase_balanced_moments
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:30.75331+00:00
-- url     : https://prove2.me/theorems/acbf7b7e-9196-5413-85d4-62758aac9c3e
-- title:
--   Balanced moments are unchanged on passing to special unitary gates
-- statement:
--   Balanced moments are unchanged on passing to special unitary gates.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
open Matrix HKOT23
open scoped ComplexConjugate

open Classical in
theorem HKOT23.FiniteSampler.unitary_global_phase_balanced_moments (d : ℕ) (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ V : Matrix.specialUnitaryGroup (Fin d) ℂ, ∀ k,
      tpeMomentMatrix (k:=k) V.val = tpeMomentMatrix (k:=k) U.val := by sorry
