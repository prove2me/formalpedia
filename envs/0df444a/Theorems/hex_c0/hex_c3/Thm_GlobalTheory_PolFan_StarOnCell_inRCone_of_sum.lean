-- Prove2me | Theorems.hex_c0.hex_c3.Thm_GlobalTheory_PolFan_StarOnCell_inRCone_of_sum
-- name    : GlobalTheory.PolFan.StarOnCell.inRCone_of_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:14.447029+00:00
-- url     : https://prove2.me/theorems/c0c392fd-e842-5b9e-94cb-ce94fd76c752
-- title:
--   Star On Cell: in RCone of sum
-- statement:
--   The Star On Cell construction uses the in RCone of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthLeOnCentreCell.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthLeOnCentreCell.lean#L42-L56

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthLeOnCentreCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarOnCell
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolFan.StarOnCell.inRCone_of_sum {p n : ℕ} {δ : Fin p → LinearMap.BilinForm ℤ X} {u : Fin n → LinearMap.BilinForm ℤ X}
    {β : LinearMap.BilinForm ℤ X} (x : Fin p → ℝ) (hx : ∀ i, 0 ≤ x i) (e : toReal β = ∑ i, x i • toReal (δ i))
    (h : ∀ i, x i ≠ 0 → InRCone u (δ i)) : InRCone u β := by sorry
