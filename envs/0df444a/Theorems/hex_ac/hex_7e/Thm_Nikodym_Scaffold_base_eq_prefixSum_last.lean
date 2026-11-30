-- Prove2me | Theorems.hex_ac.hex_7e.Thm_Nikodym_Scaffold_base_eq_prefixSum_last
-- name    : Nikodym.Scaffold.base_eq_prefixSum_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:13.847727+00:00
-- url     : https://prove2.me/theorems/ac7e78ec-650d-4c3c-b0de-9417ebcabc91
-- title:
--   Scaffold: base eq prefix Sum last
-- statement:
--   Blueprint C02: `b(w) = y_{k-1}(w)` for `k ≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L190-L196
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L190-L196

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.base_eq_prefixSum_last (hk : 0 < k) (w : Fin k → R) :
    base n q k w = prefixSum n q k w ⟨k - 1, by omega⟩ := by sorry
