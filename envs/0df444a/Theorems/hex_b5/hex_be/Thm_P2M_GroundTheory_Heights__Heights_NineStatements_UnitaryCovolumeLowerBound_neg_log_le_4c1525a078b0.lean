-- Prove2me | Theorems.hex_b5.hex_be.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_neg_log_le_4c1525a078b0
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_neg_log_le_4c1525a078b0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:51.677733+00:00
-- url     : https://prove2.me/theorems/b5becbc6-a3cb-5094-af45-ef3546fedb76
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Unitary Covolume Lower Bound neg log le 4c1525a078b0: P2 M Ground Theory Heights  Heights Nine Statements Unitary Covolume Lower Bound neg log le 4c
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Unitary Covolume Lower Bound neg log le 4c1525a078b0 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Unitary Covolume Lower Bound neg log le 4c1525a078b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/UnitaryCovolumeLowerBound.lean#L22-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/UnitaryCovolumeLowerBound.lean#L22-L70

import Mathlib
import Definitions.hex_3c.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
import Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
import Definitions.hex_bf.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsMore
import Definitions.hex_32.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsTer
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_81.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_UnitaryCovolumeLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix

theorem P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_neg_log_le_4c1525a078b0 {f ρ j' : ℕ} {lam rd nz c : ℝ} (hlam : 0 < lam) (hrd : 1 ≤ rd) (hρ : 1 ≤ ρ)
    (hρj : ρ ≤ j') (hc : c = nz * rd ^ (f * ρ)) (hmin : (lam / Real.sqrt (2 * f * ρ)) ^ (2 * f * ρ) ≤ c) :
    -Real.log nz ≤ (f * j' : ℝ) * (2 * Real.posLog (1 / lam) + Real.log (2 * f * j' * rd)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«UnitaryCovolumeLowerBound».«neg_log_le» := P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_neg_log_le_4c1525a078b0
