-- Prove2me | Theorems.hex_77.hex_81.Thm_GlobalTheory_Amp_RootMove_measurableSet_notR
-- name    : GlobalTheory.Amp.RootMove.measurableSet_notR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:08:03.200466+00:00
-- url     : https://prove2.me/theorems/77819760-08cc-407e-b91c-c61a4900460e
-- title:
--   Root Move: measurable Set not R
-- statement:
--   The Root Move construction uses the measurable Set not R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RootMeasureTransportDoubleCoset.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RootMeasureTransportDoubleCoset.lean#L62-L71

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RootMove
variable {k r : ℕ}
open MeasureTheory Matrix
open scoped ENNReal
variable {k r : ℕ}

theorem GlobalTheory.Amp.RootMove.measurableSet_notR (g : _root_.Formalism.MainNotions.S.MatKR k r) :
    MeasurableSet {x : _root_.Formalism.QuantumDeterminants.Mt k r | Matrix.of x ∉ _root_.Formalism.MainNotions.S.Rset k r g} := by sorry
