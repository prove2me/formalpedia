-- Prove2me | Theorems.hex_9b.hex_2c.Thm_Nikodym_Scaffold_prefixSum_eq_sum_filter
-- name    : Nikodym.Scaffold.prefixSum_eq_sum_filter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:27.239655+00:00
-- url     : https://prove2.me/theorems/9b2cb90f-190b-4330-853a-f00cd6a2f979
-- title:
--   Scaffold: prefix Sum eq sum filter
-- statement:
--   Blueprint C02: the prefix sum as a sum over the filter `{j | j ≤ i}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L182-L187
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L182-L187

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.prefixSum_eq_sum_filter (w : Fin k → R) (i : Fin k) :
    prefixSum n q k w i = ∑ j ∈ Finset.univ.filter (· ≤ i), (D (radix n q k) j : R) * w j := by sorry
