-- Prove2me | Theorems.hex_4c.hex_10.Thm_UnitaryProducts_Prose_jrsFunctional_mono_band_size
-- name    : UnitaryProducts.Prose.jrsFunctional_mono_band_size
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:04.496475+00:00
-- url     : https://prove2.me/theorems/4c10fec8-1af2-5965-bb6d-704fc562e61b
-- title:
--   Prose: jrs Functional mono band size
-- statement:
--   Section 3, the parenthesis after the JRS citation: increasing the eigenvalue count
--   increases `J_m`. The continuity and sign hypotheses hold for the derivative norms and the
--   positive continuous gap in the paper.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L220-L251
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L220-L251

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.jrsFunctional_mono_band_size {m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n)
    {u v g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hu0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ u s)
    (hv0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ v s)
    (hg0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s) :
    jrsFunctional m u v g ≤ jrsFunctional n u v g := by sorry
