-- Prove2me | Theorems.hex_bd.hex_5c.Thm_Nikodym_Scaffold_decoding_eq
-- name    : Nikodym.Scaffold.decoding_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:23:17.967778+00:00
-- url     : https://prove2.me/theorems/bd5c016e-e10d-516a-b971-737905d99fae
-- title:
--   Scaffold: decoding eq
-- statement:
--   Blueprint D02: decoding. If `0 < Q`, `trace ((u + Q w) ^ 2) = trace ((u' + Q w') ^ 2)`,
--   `trace (w ((u' + Q w') - (u + Q w))) = 0` and `‖emb u‖ + ‖emb u'‖ < Q`, then `w = w'`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L72-L83
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L72-L83

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.decoding_eq (h : Scaffold b σ φ K₀ K₁) {Q : ℤ} (hQ : 0 < Q) {u u' w w' : R}
    (hx : trace σ ((u + (Q : R) * w) ^ 2) = trace σ ((u' + (Q : R) * w') ^ 2))
    (hw : trace σ (w * ((u' + (Q : R) * w') - (u + (Q : R) * w))) = 0)
    (hsmall : ‖emb σ u‖ + ‖emb σ u'‖ < Q) : w = w' := by sorry
