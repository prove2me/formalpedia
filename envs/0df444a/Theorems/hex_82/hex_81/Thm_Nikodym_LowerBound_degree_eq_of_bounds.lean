-- Prove2me | Theorems.hex_82.hex_81.Thm_Nikodym_LowerBound_degree_eq_of_bounds
-- name    : Nikodym.LowerBound.degree_eq_of_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:25.665923+00:00
-- url     : https://prove2.me/theorems/8281017e-3d17-4093-89d8-478051a66a9f
-- title:
--   Lower Bound: degree eq of bounds
-- statement:
--   Blueprint A04′: `degree I = Δ` from the two-sided bound at every `t`, with `0 < Δ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L212-L216
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L212-L216

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}

theorem Nikodym.LowerBound.degree_eq_of_bounds (hΔ : 0 < Δ)
    (hlow : ∀ t, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ t, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    degree I = Δ := by sorry
