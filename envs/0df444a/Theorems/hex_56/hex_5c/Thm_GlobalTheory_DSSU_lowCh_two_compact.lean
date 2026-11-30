-- Prove2me | Theorems.hex_56.hex_5c.Thm_GlobalTheory_DSSU_lowCh_two_compact
-- name    : GlobalTheory.DSSU.lowCh_two_compact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:57:13.107675+00:00
-- url     : https://prove2.me/theorems/565c2bf9-8c21-4093-876b-b3520b6b07c4
-- title:
--   DSSU: low Ch two compact
-- statement:
--   The DSSU construction uses the low Ch two compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L254-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L254-L259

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

theorem GlobalTheory.DSSU.lowCh_two_compact (x y : ℝ) :
    (y < x → lowCh (allPos 2) ![x, y] = ![x - 1 / 2, y + 1 / 2]) ∧
      (x < y → lowCh (allPos 2) ![x, y] = ![x + 1 / 2, y - 1 / 2]) := by sorry
