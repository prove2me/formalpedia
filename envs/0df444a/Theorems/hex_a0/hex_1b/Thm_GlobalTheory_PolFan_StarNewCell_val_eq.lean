-- Prove2me | Theorems.hex_a0.hex_1b.Thm_GlobalTheory_PolFan_StarNewCell_val_eq
-- name    : GlobalTheory.PolFan.StarNewCell.val_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:58:39.395173+00:00
-- url     : https://prove2.me/theorems/a01b2f80-c2c3-55cc-9996-7e3ffeea3af1
-- title:
--   Star New Cell: val eq
-- statement:
--   The Star New Cell construction uses the val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionNewCellMultiplicityLt.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionNewCellMultiplicityLt.lean#L32-L37

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_a6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormCellMultiplicityPosStatement
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinFormCutFaceOfCellInConeStatement
import Definitions.hex_9b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinFormCutFaceOfFaceOfConeStatement
import Definitions.hex_ab.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeGeneratorsOfLinFormEqZeroStatement
import Definitions.hex_54.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqSubfamilyOfFaceSimplicialConePrimitiveStatement
import Definitions.hex_db.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardTorsionQuotSpanDvdOfRangeSubsetStatement
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentConsBalancedFormOfCoordNeZeroStatement
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellMultiplicityPositiveConeStatement
import Definitions.hex_16.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRescalePrimitiveLinearIndependentCellStatement
import Definitions.hex_99.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionNewCellMultiplicityLt
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_FormalValue_HasCoords_val_eq
import Theorems.hex_27.hex_82.Thm_GlobalTheory_OneBasis_ShortSum_val_eq
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_SS_Translates_val_eq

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
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarNewCell
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolFan.StarNewCell.val_eq (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
    {β : LinearMap.BilinForm ℤ X} {c : Fin m → ℝ} (e : toReal β = ∑ i, c i • toReal (γ i)) :
    (h β : ℝ) = ∑ i, c i * (h (γ i) : ℝ) := by sorry
