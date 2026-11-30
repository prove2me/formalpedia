-- Prove2me | Theorems.hex_85.hex_30.Thm_Nikodym_Scaffold_card_image_base
-- name    : Nikodym.Scaffold.card_image_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:32.370303+00:00
-- url     : https://prove2.me/theorems/8530dddb-22f8-5dbd-9a97-eeae4306c86d
-- title:
--   Scaffold: card image base
-- statement:
--   Blueprint C02: `|b(W)| = |W|` when `2 ρ √n < 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L410-L413
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L410-L413

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}

theorem Nikodym.Scaffold.card_image_base [DecidableEq R] (S : Scaffold b σ φ K₀ K₁)
    (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) (hq : 1 ≤ q) :
    ((digitSpace S n q k ρ).image (base n q k)).card = (digitSpace S n q k ρ).card := by sorry
