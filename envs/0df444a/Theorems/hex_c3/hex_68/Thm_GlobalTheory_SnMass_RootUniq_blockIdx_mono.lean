-- Prove2me | Theorems.hex_c3.hex_68.Thm_GlobalTheory_SnMass_RootUniq_blockIdx_mono
-- name    : GlobalTheory.SnMass.RootUniq.blockIdx_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:54:35.157125+00:00
-- url     : https://prove2.me/theorems/c368adb7-a1da-4877-9353-cdf172ceae08
-- title:
--   Root Uniq: block Idx mono
-- statement:
--   The Root Uniq construction uses the block Idx mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L13-L18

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

theorem GlobalTheory.SnMass.RootUniq.blockIdx_mono : ∀ (bs : List (ℂ × ℕ)) (i j : ℕ), i ≤ j → blockIdx bs i ≤ blockIdx bs j
  := by sorry
