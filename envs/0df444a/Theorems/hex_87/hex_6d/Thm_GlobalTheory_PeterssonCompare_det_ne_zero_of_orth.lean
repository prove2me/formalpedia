-- Prove2me | Theorems.hex_87.hex_6d.Thm_GlobalTheory_PeterssonCompare_det_ne_zero_of_orth
-- name    : GlobalTheory.PeterssonCompare.det_ne_zero_of_orth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:57.568797+00:00
-- url     : https://prove2.me/theorems/876d6b42-c963-4ce1-9d52-cab2f8901c8e
-- title:
--   Petersson Compare: det ne zero of orth
-- statement:
--   The Petersson Compare construction uses the det ne zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DetNeZeroOfOrth.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DetNeZeroOfOrth.lean#L22-L29

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_8a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LintegralUnfoldArithmeticQuotientDoubleCosetsStatement
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigidStatement
import Definitions.hex_0b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDiscreteArithGroupImageRealUnitaryStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMeasurePreservingFrameChangeProportionalHeStatement
import Definitions.hex_56.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetNeZeroOfOrth
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeterssonCompare
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf (lact_mul lact_one lact_rmul lact_inv)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.PeterssonCompare.det_ne_zero_of_orth (X : Data E r) {y : Frame X.Ψ r} (hy : y ∈ OrthFr X) (τ : X.Ψ) : (mat y τ).det ≠ 0 := by sorry
