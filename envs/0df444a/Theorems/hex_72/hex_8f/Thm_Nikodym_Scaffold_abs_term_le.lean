-- Prove2me | Theorems.hex_72.hex_8f.Thm_Nikodym_Scaffold_abs_term_le
-- name    : Nikodym.Scaffold.abs_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:58.62947+00:00
-- url     : https://prove2.me/theorems/728f648a-d0ab-53cd-91cf-c1374950ace4
-- title:
--   Scaffold: abs term le
-- statement:
--   Blueprint C02: the digit term `Dⱼ wⱼ` of a digit vector satisfies
--   `|σ (Dⱼ wⱼ)| ≤ ρ * Dⱼ Q_{j+1} = ρ * Params.D n q (j + 2)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L200-L208
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L200-L208

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.abs_term_le (S : Scaffold b σ φ K₀ K₁) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (j : Fin k) (ε : ι) :
    |σ ε ((D (radix n q k) j : R) * w j)| ≤ ρ * Params.D n q (j.val + 2) := by sorry
