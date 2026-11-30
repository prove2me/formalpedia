-- Prove2me | Theorems.hex_60.hex_5f.Thm_P2M_GlobalTheory_CapFrame_Hpk_apply__807aafb374a6
-- name    : P2M_GlobalTheory_CapFrame_Hpk_apply__807aafb374a6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:36.941221+00:00
-- url     : https://prove2.me/theorems/605f20a2-535f-548d-a438-b20a05da9577
-- title:
--   P2 M Global Theory Cap Frame Hpk apply  807aafb374a6: P2 M Global Theory Cap Frame Hpk apply  807aafb374a6
-- statement:
--   The P2 M Global Theory Cap Frame Hpk apply  807aafb374a6 construction uses the P2 M Global Theory Cap Frame Hpk apply  807aafb374a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L52-L59

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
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
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem P2M_GlobalTheory_CapFrame_Hpk_apply__807aafb374a6 (i j : Fin (2 * r + k + 1)) :
    Hpk k r i j = if i = dualIx k r j then sgnIx k r j else 0 := by sorry

alias «GlobalTheory».«CapFrame».«Hpk_apply'» := P2M_GlobalTheory_CapFrame_Hpk_apply__807aafb374a6
