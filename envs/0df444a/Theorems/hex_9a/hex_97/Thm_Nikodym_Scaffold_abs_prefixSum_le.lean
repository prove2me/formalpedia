-- Prove2me | Theorems.hex_9a.hex_97.Thm_Nikodym_Scaffold_abs_prefixSum_le
-- name    : Nikodym.Scaffold.abs_prefixSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:22.385514+00:00
-- url     : https://prove2.me/theorems/9a97bd68-f112-4aa5-a002-01fef3badb80
-- title:
--   Scaffold: abs prefix Sum le
-- statement:
--   Blueprint C02 (prefix bound): for `w ∈ W`, `yᵢ(w) ∈ box (ρ (i+1) D_{i+2})`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L211-L230
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L211-L230

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.abs_prefixSum_le (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (prefixSum n q k w i)| ≤ ρ * (i.val + 1) * Params.D n q (i.val + 2) := by sorry
