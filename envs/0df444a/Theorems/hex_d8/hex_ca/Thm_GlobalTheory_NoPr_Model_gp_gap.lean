-- Prove2me | Theorems.hex_d8.hex_ca.Thm_GlobalTheory_NoPr_Model_gp_gap
-- name    : GlobalTheory.NoPr.Model.gp_gap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:53.808568+00:00
-- url     : https://prove2.me/theorems/d8cae769-eee6-5fc7-a201-ec524950ee29
-- title:
--   Model: gp gap
-- statement:
--   The Model construction uses the gp gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AmpKF0IffGapIn.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AmpKF0IffGapIn.lean#L64-L67

import Mathlib
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKFIff
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndDecInfAndKFinSmooth
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_c8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKF0IffGapIn
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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

theorem GlobalTheory.NoPr.Model.gp_gap {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ} (H : Gp k r ε mu) :
    1 ≤ k ∧ ∀ a b, ε a ≠ ε b → 120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ |mu a - mu b| := by sorry
