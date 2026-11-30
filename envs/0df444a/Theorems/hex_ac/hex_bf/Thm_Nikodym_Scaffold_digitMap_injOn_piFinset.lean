-- Prove2me | Theorems.hex_ac.hex_bf.Thm_Nikodym_Scaffold_digitMap_injOn_piFinset
-- name    : Nikodym.Scaffold.digitMap_injOn_piFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:23:32.054611+00:00
-- url     : https://prove2.me/theorems/acbfb3d5-17b2-5da7-8a98-73ca61761f0c
-- title:
--   Scaffold: digit Map inj On pi Finset
-- statement:
--   Blueprint D01: the digit map `w ↦ ∑ i, D Q i * w i` is injective on the finite product
--   `Fintype.piFinset fun i ↦ boxFinset (ρ * Q i)` whenever `2 ρ √n < 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L231-L238
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L231-L238

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.digitMap_injOn_piFinset (h : Scaffold b σ φ K₀ K₁) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) :
    Set.InjOn (fun w : Fin k → R ↦ ∑ i, (D Q i : R) * w i)
      ↑(Fintype.piFinset fun i ↦ h.boxFinset (ρ * Q i)) := by sorry
