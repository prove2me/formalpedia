-- Prove2me | Theorems.hex_4c.hex_09.Thm_GlobalTheory_PolFan_inRCone_append_left
-- name    : GlobalTheory.PolFan.inRCone_append_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:44:18.540557+00:00
-- url     : https://prove2.me/theorems/4c09fa83-8cb7-5a86-bfe8-8d85ad5d20bb
-- title:
--   Pol Fan: in RCone append left
-- statement:
--   The Pol Fan construction uses the in RCone append left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BarycentricSubdivisionStarStepCells.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BarycentricSubdivisionStarStepCells.lean#L21-L23

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFanStatement
import Definitions.hex_19.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormIndicatorZeroOneBarycentresPolyFanStatement
import Definitions.hex_f7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCellStatement
import Definitions.hex_ab.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntLinearFormCuttingSubcellStatement
import Definitions.hex_2c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGeneratorsStatement
import Definitions.hex_a8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStageStatement
import Definitions.hex_48.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BarycentricSubdivisionStarStepCells
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolFan.inRCone_append_left {b a : ℕ} (v : Fin b → LinearMap.BilinForm ℤ X) (u : Fin a → LinearMap.BilinForm ℤ X)
    {β : LinearMap.BilinForm ℤ X} (h : InRCone v β) : InRCone (Fin.append v u) β := by sorry
