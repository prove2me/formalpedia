-- Prove2me | Theorems.hex_d6.hex_3a.Thm_P2M_Nikodym_Scaffold_abs_base_le_M__5ba8dd0c8208
-- name    : P2M_Nikodym_Scaffold_abs_base_le_M__5ba8dd0c8208
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:36:04.55441+00:00
-- url     : https://prove2.me/theorems/d63ab226-c269-56ae-980d-442c1dfff76f
-- title:
--   P2 M Nikodym Scaffold abs base le M  5ba8dd0c8208: P2 M Nikodym Scaffold abs base le M  5ba8dd0c8208
-- statement:
--   Blueprint C02: for `w ∈ W`, `b(w) ∈ box (ρ h M)` with `h = k + 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L261-L266
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L261-L266

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem P2M_Nikodym_Scaffold_abs_base_le_M__5ba8dd0c8208 (S : Scaffold b σ φ K₀ K₁) (hn : 1 ≤ n) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * (k + 1) * Params.M n q := by sorry

alias «Nikodym».«Scaffold».«abs_base_le_M'» := P2M_Nikodym_Scaffold_abs_base_le_M__5ba8dd0c8208
