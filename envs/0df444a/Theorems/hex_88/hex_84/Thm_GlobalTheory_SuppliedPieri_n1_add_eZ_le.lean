-- Prove2me | Theorems.hex_88.hex_84.Thm_GlobalTheory_SuppliedPieri_n1_add_eZ_le
-- name    : GlobalTheory.SuppliedPieri.n1_add_eZ_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:54:37.794625+00:00
-- url     : https://prove2.me/theorems/8884f30a-50d2-57be-b317-14bd8dd662a3
-- title:
--   Supplied Pieri: n1 add e Z le
-- statement:
--   The Supplied Pieri construction uses the n1 add e Z le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/N1AddEZLe.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/N1AddEZLe.lean#L18-L25

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGapStatement
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRegularRepBesselBigCellVectorEqBesselStatement
import Definitions.hex_e5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalSpanDualStatement
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermCmpWedgeEqDet
import Definitions.hex_c3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_N1AddEZLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SuppliedPieri

theorem GlobalTheory.SuppliedPieri.n1_add_eZ_le {n : ℕ} (ν : Fin n → ℤ) (I : Finset (Fin n)) : n1 (ν + eZ I) ≤ n1 ν + I.card := by sorry
