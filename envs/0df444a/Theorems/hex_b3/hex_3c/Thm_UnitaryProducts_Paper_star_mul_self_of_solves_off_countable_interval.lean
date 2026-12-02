-- Prove2me | Theorems.hex_b3.hex_3c.Thm_UnitaryProducts_Paper_star_mul_self_of_solves_off_countable_interval
-- name    : UnitaryProducts.Paper.star_mul_self_of_solves_off_countable_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:41:26.515748+00:00
-- url     : https://prove2.me/theorems/b33c284b-87c8-4c7e-ac2c-2bb4a5c654a8
-- title:
--   Paper: star mul self of solves off countable interval
-- statement:
--   The next sentence of §2: every continuous solution of the Hermitian equation with
--   `U(a)=1` is unitary, on an arbitrary interval `[a,b]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L130-L152
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L130-L152

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.star_mul_self_of_solves_off_countable_interval {H U : ℝ → 𝕄} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable)
    (hH : ∀ t ∈ Icc a b, (H t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b)) (hUa : U a = 1)
    (hU : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt U (-I • (H t * U t)) t) :
    ∀ t ∈ Icc a b, star (U t) * U t = 1 := by sorry
