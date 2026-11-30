-- Prove2me | Theorems.hex_85.hex_e4.Thm_GlobalTheory_SnMass_RootUniq_zhat_move
-- name    : GlobalTheory.SnMass.RootUniq.zhat_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:20:58.937202+00:00
-- url     : https://prove2.me/theorems/85e466cf-e7ad-5ffe-80af-ef917baaf711
-- title:
--   Root Uniq: zhat move
-- statement:
--   The Root Uniq construction uses the zhat move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L301-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L301-L312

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

theorem GlobalTheory.SnMass.RootUniq.zhat_move {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {a b : Mat k r}
    (ha : a ∈ Nset k r) (hb : b ∈ Nset k r) (g : Mat k r) :
    (Uof k r z a)ᴴ * Zhat k r z z' (a * g * b) = Zhat k r z z' g * Uof k r z' b := by sorry
