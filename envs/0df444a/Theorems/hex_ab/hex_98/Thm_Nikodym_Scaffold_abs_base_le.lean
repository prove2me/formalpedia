-- Prove2me | Theorems.hex_ab.hex_98.Thm_Nikodym_Scaffold_abs_base_le
-- name    : Nikodym.Scaffold.abs_base_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:00.119849+00:00
-- url     : https://prove2.me/theorems/ab980624-5cdf-4815-a7e4-a3c073db001a
-- title:
--   Scaffold: abs base le
-- statement:
--   Blueprint C02 (prefix bound for the base point): for `w ∈ W`, `b(w) ∈ box (ρ k D_{k+1})`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L233-L249
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L233-L249

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.abs_base_le (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * k * Params.D n q (k + 1) := by sorry
