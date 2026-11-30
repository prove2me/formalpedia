-- Prove2me | Theorems.hex_93.hex_0d.Thm_GlobalTheory_SnMass_RootUniq_pt_move
-- name    : GlobalTheory.SnMass.RootUniq.pt_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:24:54.97506+00:00
-- url     : https://prove2.me/theorems/930d5b2e-187d-4f4a-a8b0-16eb4fec0bfc
-- title:
--   Root Uniq: pt move
-- statement:
--   The Root Uniq construction uses the pt move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L314-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L314-L331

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

theorem GlobalTheory.SnMass.RootUniq.pt_move {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {a b g : Mat k r}
    (ha : a ∈ Nset k r) (hb : b ∈ Nset k r) {p p' : Point ℂ (r + 1)} (hp : ZhatO k r z z' g = ptMat p)
    (hp' : ZhatO k r z z' (a * g * b) = ptMat p') :
    p = p' ∧ ∀ c d : Fin (r + 1), blockIdx p.1 c.val < blockIdx p.1 d.val → Uof k r z' b c d = 0 := by sorry
