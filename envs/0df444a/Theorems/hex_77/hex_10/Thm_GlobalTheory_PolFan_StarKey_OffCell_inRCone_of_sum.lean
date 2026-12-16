-- Prove2me | Theorems.hex_77.hex_10.Thm_GlobalTheory_PolFan_StarKey_OffCell_inRCone_of_sum
-- name    : GlobalTheory.PolFan.StarKey.OffCell.inRCone_of_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:47:01.378008+00:00
-- url     : https://prove2.me/theorems/77102180-c455-5e7b-ab9a-4593151d3639
-- title:
--   Off Cell: in RCone of sum
-- statement:
--   The Off Cell construction uses the in RCone of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionEstimateOffCentreCell.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionEstimateOffCentreCell.lean#L21-L34

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_9b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthLeOnCentreCellStatement
import Definitions.hex_1c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionEstimateOffCentreCell
import Theorems.hex_c0.hex_c3.Thm_GlobalTheory_PolFan_StarOnCell_inRCone_of_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarKey GlobalTheory.PolFan.StarKey.OffCell

theorem GlobalTheory.PolFan.StarKey.OffCell.inRCone_of_sum {X : Type} [AddCommGroup X] {n m : ℕ} {u : Fin n → LinearMap.BilinForm ℤ X}
    {γ : Fin m → LinearMap.BilinForm ℤ X} {β : LinearMap.BilinForm ℤ X} {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hsum : toReal β = ∑ i, t i • toReal (u i)) (h : ∀ i, t i ≠ 0 → InRCone γ (u i)) : InRCone γ β := by sorry
