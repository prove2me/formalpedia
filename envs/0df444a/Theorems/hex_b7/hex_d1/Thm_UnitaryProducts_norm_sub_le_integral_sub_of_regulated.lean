-- Prove2me | Theorems.hex_b7.hex_d1.Thm_UnitaryProducts_norm_sub_le_integral_sub_of_regulated
-- name    : UnitaryProducts.norm_sub_le_integral_sub_of_regulated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:16:09.098795+00:00
-- url     : https://prove2.me/theorems/b7d1908c-5f6b-53a9-80c9-313a22bdaee7
-- title:
--   Unitary Products: norm sub le integral sub of regulated
-- statement:
--   Duhamel's estimate (2.3) for regulated generators $H$, $G$: the integrability of
--   $\|H - G\|$ follows from regulatedness. Used by `duhamel` (equation (2.3)).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedDuhamel.lean#L62-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedDuhamel.lean#L62-L73

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_42.hex_15.Def_UnitaryProducts_Evolution_RegulatedDuhamel
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_sub_le_integral_sub_of_regulated {H G U V : ℝ → 𝕄} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (H t * U t)) (Icc a b) t)
    (hV : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt V (-I • (G t * V t)) (Icc a b) t)
    (hUU : ∀ t ∈ Icc a b, star (U t) * U t = 1)
    (hVV : ∀ t ∈ Icc a b, star (V t) * V t = 1)
    (hUV : U a = V a)
    (hHreg : Regulated H a b) (hGreg : Regulated G a b) :
    ‖U b - V b‖ ≤ ∫ t in a..b, ‖H t - G t‖ := by sorry
