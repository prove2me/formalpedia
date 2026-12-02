-- Prove2me | Theorems.hex_c2.hex_ad.Thm_UnitaryProducts_Paper_evolution_eq_of_solves_off_countable_interval
-- name    : UnitaryProducts.Paper.evolution_eq_of_solves_off_countable_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:20.668769+00:00
-- url     : https://prove2.me/theorems/c2addefe-d2f6-5eac-85f1-29bbf5df122e
-- title:
--   Paper: evolution eq of solves off countable interval
-- statement:
--   The uniqueness assertion in §2 applies to continuous solutions before unitarity is known.
--   Neither candidate is assumed unitary, and Hermiticity alone suffices for uniqueness.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L91-L126
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L91-L126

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

theorem UnitaryProducts.Paper.evolution_eq_of_solves_off_countable_interval {H U V : ℝ → 𝕄} {a b : ℝ}
    (S R : Set ℝ) (hS : S.Countable) (hR : R.Countable)
    (hH : ∀ t ∈ Icc a b, (H t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hUa : U a = 1) (hVa : V a = 1)
    (hU : ∀ t ∈ Ioo a b, t ∉ S →
      HasDerivWithinAt U (-I • (H t * U t)) (Icc a b) t)
    (hV : ∀ t ∈ Ioo a b, t ∉ R →
      HasDerivWithinAt V (-I • (H t * V t)) (Icc a b) t) :
    EqOn U V (Icc a b) := by sorry
