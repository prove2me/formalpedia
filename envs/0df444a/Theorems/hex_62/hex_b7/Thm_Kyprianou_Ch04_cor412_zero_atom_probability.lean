-- Prove2me | Theorems.hex_62.hex_b7.Thm_Kyprianou_Ch04_cor412_zero_atom_probability
-- name    : Kyprianou.Ch04.cor412_zero_atom_probability
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T07:52:07.122383+00:00
-- url     : https://prove2.me/theorems/62b75d73-e0db-4e93-b0e1-8a84bee587f5
-- title:
--   The perpetual negative infimum has zero atom equal to right mean divided by drift
-- statement:
--   The perpetual negative infimum has zero atom equal to right mean divided by drift.
-- source:
--   Kyprianou (2006), Chapter 4, Corollary 4.12.

import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d8.hex_8a.Thm_Kyprianou_Ch03_exercise35LaplaceExponentRegularity
import Theorems.hex_32.hex_3d.Thm_Kyprianou_Ch04_cor412_secant_deriv
import Theorems.hex_89.hex_71.Thm_Kyprianou_Ch04_cor412_positive_exponent
import Theorems.hex_cf.hex_be.Thm_Kyprianou_Ch04_cor412_lower_bounded
import Theorems.hex_af.hex_14.Thm_Kyprianou_Ch04_cor412_alltime_measurable
import Theorems.hex_07.hex_10.Thm_Kyprianou_Ch04_cor412_perpetual_transform
import Theorems.hex_4f.hex_fc.Thm_Kyprianou_Ch04_cor412_frequency_limit
import Theorems.hex_30.hex_c4.Thm_Kyprianou_Ch04_cor412_zero_atom_path
import Theorems.hex_a2.hex_a2.Thm_Kyprianou_Ch04_cor412_finite_iff_negative
import Theorems.hex_b6.hex_e5.Thm_AvramDividend_Classical_nonnegative_laplace_transform_atom_zero_limit_nat
import Theorems.hex_91.hex_09.Thm_Kyprianou_Ch04_cor412_extended_perpetual_transform
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.cor412_zero_atom_probability
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F)
    (hBV : L.BoundedVariation) (hd : 0 < L.drift)
    (hm : 0 < derivWithin L.ψ (Ici (0 : ℝ)) 0) :
    let B : Set Omega := {w | BddBelow (range (fun t : NNReal => L.X t w))}
    let D : Omega → ℝ := B.indicator (fun w => -sInf (range (fun t => L.X t w)))
    (P {w : Omega | D w = 0}).toReal = derivWithin L.ψ (Ici 0) 0 / L.drift := by sorry
