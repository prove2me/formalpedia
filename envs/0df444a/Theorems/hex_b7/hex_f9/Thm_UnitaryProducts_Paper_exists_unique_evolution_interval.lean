-- Prove2me | Theorems.hex_b7.hex_f9.Thm_UnitaryProducts_Paper_exists_unique_evolution_interval
-- name    : UnitaryProducts.Paper.exists_unique_evolution_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:20.067755+00:00
-- url     : https://prove2.me/theorems/b7f9304d-0cd4-5dd7-b524-21ff47e54d0f
-- title:
--   Paper: exists unique evolution interval
-- statement:
--   The unnumbered existence claim in §2 on the paper's interval `[a,b]`:
--   every regulated Hermitian family generates a unique evolution starting at `a`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L59-L87
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L59-L87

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

theorem UnitaryProducts.Paper.exists_unique_evolution_interval (H : ℝ → 𝕄) (a b : ℝ) (hab : a ≤ b)
    (hH : ∀ t ∈ Icc a b, (H t).IsHermitian) (hreg : IsRegulated H a b) :
    ∃ U : ℝ → 𝕄, IsEvolution H U a b ∧
      ∀ V : ℝ → 𝕄, IsEvolution H V a b → EqOn V U (Icc a b) := by sorry
