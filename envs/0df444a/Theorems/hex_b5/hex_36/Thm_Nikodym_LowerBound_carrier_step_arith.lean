-- Prove2me | Theorems.hex_b5.hex_36.Thm_Nikodym_LowerBound_carrier_step_arith
-- name    : Nikodym.LowerBound.carrier_step_arith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:55:20.006371+00:00
-- url     : https://prove2.me/theorems/b53657b9-549d-5c83-a42b-a6d8471127fb
-- title:
--   Lower Bound: carrier step arith
-- statement:
--   Blueprint C09 (inductive step), Section 5 of the blueprint. From the inductive hypothesis
--   `Ls ^ n * q ≤ (C ΔJ) ^ n * q ^ (k n)` on the selected component, the selection inequality
--   `L ΔJ ≤ Ls (T Δ)`, the degree bound `T ≤ r q` and the multiplicity bound
--   `r L ≤ C Δ q ^ (k + 1)`, deduce `L ^ (2 n) * q ≤ (C Δ) ^ (2 n) * q ^ ((k + 1) 2 n)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean#L60-L87
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean#L60-L87

import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
universe u
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.carrier_step_arith {L Ls ΔJ Δ T r q C k n : ℕ} (hΔJ : 0 < ΔJ)
    (h1 : Ls ^ n * q ≤ (C * ΔJ) ^ n * q ^ (k * n))
    (h2 : L * ΔJ ≤ Ls * (T * Δ))
    (h3 : T ≤ r * q)
    (h4 : r * L ≤ C * (Δ * q ^ (k + 1))) :
    L ^ (n * 2) * q ≤ (C * Δ) ^ (n * 2) * q ^ ((k + 1) * (n * 2)) := by sorry
