-- Prove2me | Theorems.hex_a2.hex_0d.Thm_Nikodym_Scaffold_tangent_hypothesis
-- name    : Nikodym.Scaffold.tangent_hypothesis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:39.527172+00:00
-- url     : https://prove2.me/theorems/a20d2b72-30e3-459c-8811-312093b0cb14
-- title:
--   Scaffold: tangent hypothesis
-- statement:
--   Blueprint T01 (main statement): the product set `P = ptSet φ n q k A B` satisfies the
--   hypothesis of P01: through every `u ∈ P` there is a direction `v ≠ 0` whose punctured line
--   `u + t v` (`t ≠ 0`) misses `P`. Here `A ⊆ box (γ M)` is a trace fiber and `B ⊆ digitSpace` is a
--   color class, with `ρ = 1 / (100 (k + 1) √n)` and `γ = 1 / 10`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L561-L575
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L561-L575

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ} [DecidableEq F]

theorem Nikodym.Scaffold.tangent_hypothesis (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {s : ℤ} {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    (hAs : ∀ a ∈ A, trace σ a = s) {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ)
    (hBc : ∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w') :
    ∀ u ∈ ptSet φ n q k A B, ∃ v : Fin (k + 1) → F, v ≠ 0 ∧
      ∀ t : F, t ≠ 0 → u + t • v ∉ ptSet φ n q k A B := by sorry
