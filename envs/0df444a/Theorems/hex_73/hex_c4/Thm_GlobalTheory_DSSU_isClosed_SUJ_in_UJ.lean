-- Prove2me | Theorems.hex_73.hex_c4.Thm_GlobalTheory_DSSU_isClosed_SUJ_in_UJ
-- name    : GlobalTheory.DSSU.isClosed_SUJ_in_UJ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:11:41.447854+00:00
-- url     : https://prove2.me/theorems/73c4b438-f95d-5aa3-9376-31fbe060a28f
-- title:
--   DSSU: is Closed SUJ in UJ
-- statement:
--   The DSSU construction uses the is Closed SUJ in UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L179-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L179-L180

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DSSU
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [instance] Fam.nacg Fam.ips

theorem GlobalTheory.DSSU.isClosed_SUJ_in_UJ (ε : Fin n → Bool) : IsClosed (SUJ ε : Set (UJ ε)) := by sorry
