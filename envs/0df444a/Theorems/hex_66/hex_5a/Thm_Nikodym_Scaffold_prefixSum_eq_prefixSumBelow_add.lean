-- Prove2me | Theorems.hex_66.hex_5a.Thm_Nikodym_Scaffold_prefixSum_eq_prefixSumBelow_add
-- name    : Nikodym.Scaffold.prefixSum_eq_prefixSumBelow_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:43:07.779004+00:00
-- url     : https://prove2.me/theorems/665af6d0-6af9-5e84-85a8-564e1a7de635
-- title:
--   Scaffold: prefix Sum eq prefix Sum Below add
-- statement:
--   Blueprint T01c: `yᵢ(w) = y_{i-1}(w) + Dᵢ wᵢ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L353-L356
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L353-L356

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.prefixSum_eq_prefixSumBelow_add (w : Fin k → R) (i : Fin k) :
    prefixSum n q k w i = prefixSumBelow n q k w i + (D (radix n q k) i : R) * w i := by sorry
