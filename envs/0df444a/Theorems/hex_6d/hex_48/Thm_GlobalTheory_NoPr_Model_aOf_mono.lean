-- Prove2me | Theorems.hex_6d.hex_48.Thm_GlobalTheory_NoPr_Model_aOf_mono
-- name    : GlobalTheory.NoPr.Model.aOf_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:44:23.030672+00:00
-- url     : https://prove2.me/theorems/6d48f4f9-01ba-5348-8fab-52d8cf2dfc8c
-- title:
--   Model: a Of mono
-- statement:
--   The Model construction uses the a Of mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AmpKF0IffGapIn.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AmpKF0IffGapIn.lean#L16-L18

import Mathlib
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKFIff
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndDecInfAndKFinSmooth
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_c8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKF0IffGapIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.NoPr GlobalTheory.NoPr.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.ThreeDimData

theorem GlobalTheory.NoPr.Model.aOf_mono (r : ℕ) {h h' : ℝ} (hh : h ≤ h') : aOf r h ≤ aOf r h' := by sorry
