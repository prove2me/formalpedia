-- Prove2me | Theorems.hex_57.hex_5a.Thm_P2M_GlobalTheory_SnMass_RootUniq_conj_mem__7ddb01f98014
-- name    : P2M_GlobalTheory_SnMass_RootUniq_conj_mem__7ddb01f98014
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:09:56.551783+00:00
-- url     : https://prove2.me/theorems/575ac158-c762-572d-8a7e-0aca6d7a8dfa
-- title:
--   P2 M Global Theory Sn Mass Root Uniq conj mem  7ddb01f98014: P2 M Global Theory Sn Mass Root Uniq conj mem  7ddb01f98014
-- statement:
--   The P2 M Global Theory Sn Mass Root Uniq conj mem  7ddb01f98014 construction uses the P2 M Global Theory Sn Mass Root Uniq conj mem  7ddb01f98014 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L471-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L471-L479

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}

theorem P2M_GlobalTheory_SnMass_RootUniq_conj_mem__7ddb01f98014 {P Q g x : Mat k r} (hP : P ∈ Nset k r) (hQ : Q ∈ Nset k r) (hx : x ∈ Rset k r g) :
    P⁻¹ * x * P ∈ Rset k r (Q * g * P) := by sorry

alias «GlobalTheory».«SnMass».«RootUniq».«conj_mem'» := P2M_GlobalTheory_SnMass_RootUniq_conj_mem__7ddb01f98014
