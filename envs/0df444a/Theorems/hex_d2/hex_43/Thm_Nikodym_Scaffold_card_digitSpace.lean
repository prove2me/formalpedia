-- Prove2me | Theorems.hex_d2.hex_43.Thm_Nikodym_Scaffold_card_digitSpace
-- name    : Nikodym.Scaffold.card_digitSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:35:36.261827+00:00
-- url     : https://prove2.me/theorems/d243f9ed-b755-562a-8ed2-7d58fa43e740
-- title:
--   Scaffold: card digit Space
-- statement:
--   Blueprint C02: `|W| = ∏ i, |boxFinset (ρ * Q_{i+1})|`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L177-L179
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L177-L179

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.card_digitSpace (S : Scaffold b σ φ K₀ K₁) :
    (digitSpace S n q k ρ).card = ∏ i, (S.boxFinset (ρ * radix n q k i)).card := by sorry
