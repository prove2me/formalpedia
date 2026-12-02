-- Prove2me | Theorems.hex_69.hex_34.Thm_UnitaryProducts_exists_pieces_of_regulated
-- name    : UnitaryProducts.exists_pieces_of_regulated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:06.398843+00:00
-- url     : https://prove2.me/theorems/69346b1f-af04-5f68-9209-8377c298bef3
-- title:
--   Unitary Products: exists pieces of regulated
-- statement:
--   **A regulated family is uniformly close to a step function** (Dieudonné (7.6.1), cited after
--   Definition 2.1). For every $\varepsilon > 0$ there is a partition of $[0,T]$ into finitely many
--   pieces of positive length and a sample point $c_j \in [0,T]$ for each piece such that $H$ stays
--   within $\varepsilon$ of $H(c_j)$ on the open interior of the piece. Same output shape as
--   `exists_pieces_of_gauge_eps`, without a bound on the number of pieces.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Regulated.lean#L81-L149
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Regulated.lean#L81-L149

module
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.exists_pieces_of_regulated {H : ℝ → 𝕄} {T : ℝ} (hT : 0 ≤ T) (hH : Regulated H 0 T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (τ : ℕ → ℝ) (c : ℕ → ℝ), (∀ j, 0 < τ j) ∧ switchTime τ m = T ∧
      (∀ j < m, c j ∈ Icc 0 T) ∧
      (∀ j < m, ∀ t ∈ Ioo (switchTime τ j) (switchTime τ (j + 1)), ‖H t - H (c j)‖ ≤ ε) := by sorry
