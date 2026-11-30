-- Prove2me | Theorems.hex_a1.hex_54.Thm_Nikodym_Scaffold_abs_base_le_M
-- name    : Nikodym.Scaffold.abs_base_le_M
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:59.52313+00:00
-- url     : https://prove2.me/theorems/a1544024-1d68-447f-94a8-68ce67225bb8
-- title:
--   Scaffold: abs base le M
-- statement:
--   Blueprint C02: for `w ∈ W`, `b(w) ∈ box (ρ k M)` (using `D_{k+1} ≤ M` from Q01).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L252-L258
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L252-L258

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.abs_base_le_M (S : Scaffold b σ φ K₀ K₁) (hn : 1 ≤ n) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * k * Params.M n q := by sorry
