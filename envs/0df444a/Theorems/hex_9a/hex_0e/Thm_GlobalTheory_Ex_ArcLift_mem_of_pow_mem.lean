-- Prove2me | Theorems.hex_9a.hex_0e.Thm_GlobalTheory_Ex_ArcLift_mem_of_pow_mem
-- name    : GlobalTheory.Ex.ArcLift.mem_of_pow_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:20:28.089349+00:00
-- url     : https://prove2.me/theorems/9a0e39c3-f8c7-5ffe-944f-83e88701aa6b
-- title:
--   Arc Lift: mem of pow mem
-- statement:
--   The Arc Lift construction uses the mem of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcIsometryTorsionIntegralGauge.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcIsometryTorsionIntegralGauge.lean#L13-L17

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValuesStatement
import Definitions.hex_f2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcIsometryTorsionIntegralGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ArcLift

theorem GlobalTheory.Ex.ArcLift.mem_of_pow_mem {K : Type} [Field K] (W : ValuationSubring K) {x : K} {n : ℕ} (hn : n ≠ 0) (h : x ^ n ∈ W) :
    x ∈ W := by sorry
