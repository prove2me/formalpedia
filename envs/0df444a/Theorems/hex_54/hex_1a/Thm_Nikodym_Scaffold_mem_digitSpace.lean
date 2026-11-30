-- Prove2me | Theorems.hex_54.hex_1a.Thm_Nikodym_Scaffold_mem_digitSpace
-- name    : Nikodym.Scaffold.mem_digitSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:58:05.153738+00:00
-- url     : https://prove2.me/theorems/541aed34-520b-550d-92de-73bcc9748b6d
-- title:
--   Scaffold: mem digit Space
-- statement:
--   Blueprint C02: membership in the digit space.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L172-L174
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L172-L174

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.mem_digitSpace (S : Scaffold b σ φ K₀ K₁) {w : Fin k → R} :
    w ∈ digitSpace S n q k ρ ↔ ∀ i ε, |σ ε (w i)| ≤ ρ * radix n q k i := by sorry
