-- Prove2me | Theorems.hex_a7.hex_a0.Thm_HKOT23_FiniteSampler_rational_two_generator_dense_SU2
-- name    : HKOT23.FiniteSampler.rational_two_generator_dense_SU2
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:55:32.521603+00:00
-- url     : https://prove2.me/theorems/a7a0f922-067c-5000-981c-71efcc273f88
-- title:
--   Two Gaussian-rational generators with dense subgroup in SU(2)
-- statement:
--   The special unitary planar rotation with entries three fifths and four fifths and the diagonal phase formed from the corresponding complex unit number generate a dense subgroup. Both gates have Gaussian integer numerators over denominator five.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
set_option autoImplicit false
open Matrix Complex

open Classical in
theorem HKOT23.FiniteSampler.rational_two_generator_dense_SU2 :
    ∃ (R P : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      R.val = !![3/5,4/5;-4/5,3/5] ∧
      P.val = !![3/5+(4/5)*Complex.I,0;0,3/5-(4/5)*Complex.I] ∧
      Dense ((Subgroup.closure ({R,P} : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ)) : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by sorry
