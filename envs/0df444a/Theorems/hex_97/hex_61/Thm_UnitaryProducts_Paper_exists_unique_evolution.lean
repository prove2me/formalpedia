-- Prove2me | Theorems.hex_97.hex_61.Thm_UnitaryProducts_Paper_exists_unique_evolution
-- name    : UnitaryProducts.Paper.exists_unique_evolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:20.063298+00:00
-- url     : https://prove2.me/theorems/97615580-e33e-58d9-b8f3-2d965f7c76bd
-- title:
--   Paper: exists unique evolution
-- statement:
--   **Existence and uniqueness of evolutions** (§2.1, unnumbered). Every regulated Hermitian family
--   $H$ on $[0,T]$ generates exactly one $U$.
--
--   Reading the statement against the paper:
--   * "Exactly one" is existence together with `EqOn V U (Icc 0 T)` for every `V` that $H$
--     generates: the evolution is unique on $[0,T]$, and its values outside $[0,T]$ are irrelevant.
--   * `hH` is the paper's standing assumption that families are Hermitian.
--
--   The proof projects existence and uniqueness out of `regulated_evolution_rounded`, that is, out of
--   `regulated_evolution`. The route differs from the paper's, which cites Dieudonné: existence is
--   built by hand as a uniform limit of evolutions of step approximations of $H$, with dominated
--   convergence for the integral equation; unitarity comes from $(U^\dagger U)'=0$ off a countable
--   set, as in the paper; and uniqueness comes from the Duhamel bound `duhamel`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/EvolutionAndFineSteps.lean#L42-L46
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/EvolutionAndFineSteps.lean#L42-L46

module
public import Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator ENNReal
open Complex Set MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.exists_unique_evolution (H : ℝ → 𝕄) (T : ℝ) (hT : 0 < T)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hreg : IsRegulated H 0 T) :
    ∃ U : ℝ → 𝕄, IsEvolution H U 0 T ∧
      ∀ V : ℝ → 𝕄, IsEvolution H V 0 T → EqOn V U (Icc 0 T) := by sorry
