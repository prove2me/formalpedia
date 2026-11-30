-- Prove2me | Theorems.hex_c1.hex_01.Thm_GlobalTheory_DSSU_mem_UJset_allPos_iff
-- name    : GlobalTheory.DSSU.mem_UJset_allPos_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:10:19.228481+00:00
-- url     : https://prove2.me/theorems/c10174cb-c984-5eee-a518-41f547916eef
-- title:
--   DSSU: mem UJset all Pos iff
-- statement:
--   The DSSU construction uses the mem UJset all Pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L194-L195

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

theorem GlobalTheory.DSSU.mem_UJset_allPos_iff (g : Matrix (Fin n) (Fin n) ℂ) : g ∈ UJset (allPos n) ↔ g ∈ Kset (allPos n) := by sorry
