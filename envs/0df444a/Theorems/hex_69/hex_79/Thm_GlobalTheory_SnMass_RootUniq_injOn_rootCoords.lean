-- Prove2me | Theorems.hex_69.hex_79.Thm_GlobalTheory_SnMass_RootUniq_injOn_rootCoords
-- name    : GlobalTheory.SnMass.RootUniq.injOn_rootCoords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:00:56.550132+00:00
-- url     : https://prove2.me/theorems/6979b17e-fd0e-51d3-aa82-41fea5bc9435
-- title:
--   Root Uniq: inj On root Coords
-- statement:
--   The Root Uniq construction uses the inj On root Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L418-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L418-L469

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

theorem GlobalTheory.SnMass.RootUniq.injOn_rootCoords {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {g : Mat k r}
    (hg : g ∈ GG k r) (hG : Gf k r z z' g ≠ 0) {p : Point ℂ (r + 1)} (hp : ZhatO k r z z' g = ptMat p) :
    Set.InjOn (rootCoords k r z' p) {x : Mt k r | Matrix.of x ∈ Rset k r g} := by sorry
