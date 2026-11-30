-- Prove2me | Theorems.hex_b2.hex_1a.Thm_Nikodym_Scaffold_exists_trace_fiber
-- name    : Nikodym.Scaffold.exists_trace_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:36.375903+00:00
-- url     : https://prove2.me/theorems/b21a0fa4-a9fd-56cd-879f-213c62a34314
-- title:
--   Scaffold: exists trace fiber
-- statement:
--   Blueprint C01: the trace fiber. Under `Scaffold` with `K₀ > 0`, for every real `T ≥ 1` there is
--   an integer `s` and a `Finset` `A ⊆ boxFinset T` on which the trace is constantly `s`, with
--   `(T / (n * K₀)) ^ n / ((2 * n + 1) * T) ≤ #A`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L63-L104
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L63-L104

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.exists_trace_fiber (h : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) {T : ℝ} (hT : 1 ≤ T) :
    ∃ (s : ℤ) (A : Finset R), A ⊆ h.boxFinset T ∧ (∀ a ∈ A, trace σ a = s) ∧
      (T / (Fintype.card ι * K₀)) ^ Fintype.card ι / ((2 * Fintype.card ι + 1) * T) ≤
        (A.card : ℝ) := by sorry
