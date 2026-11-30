-- Prove2me | Theorems.hex_c6.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsSmoothVolume_equiv_8a408da1c8d9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsSmoothVolume_equiv_8a408da1c8d9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:24:46.691142+00:00
-- url     : https://prove2.me/theorems/c620b619-4f53-4fca-9379-9d0364b171fb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Is Smooth Volume equiv 8a408da1c8d9: P2 M Ground Theory Heights  Heights Hilbert Samuel Is Smooth Volume equiv 8a408da1c8d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Is Smooth Volume equiv 8a408da1c8d9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Is Smooth Volume equiv 8a408da1c8d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L123-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L123-L134

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsSmoothVolume_equiv_8a408da1c8d9 {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] (A : FinHolAtlas e X)
    (dV : Measure X) :
    IsSmoothVolume A dV ↔ @IndefiniteRowSideFullHecke.HilbertSamuel.IsSmoothVolume e X _ (chartedSpaceOfAtlas A) _ dV := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IsSmoothVolume».«equiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsSmoothVolume_equiv_8a408da1c8d9
