-- Prove2me | Theorems.hex_63.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eventually_ncard_inter_lt_bf0ee8fe8ce5
-- name    : P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eventually_ncard_inter_lt_bf0ee8fe8ce5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:31.1153+00:00
-- url     : https://prove2.me/theorems/63a0827c-6dcf-5a8c-b5a8-8414ad510411
-- title:
--   P2 M Ground Theory Heights  Heights Torsion Equidistribution eventually ncard inter lt bf0ee8fe8ce5: P2 M Ground Theory Heights  Heights Torsion Equidistribution eventually ncard inter lt bf0ee8fe8ce5
-- statement:
--   The P2 M Ground Theory Heights  Heights Torsion Equidistribution eventually ncard inter lt bf0ee8fe8ce5 construction uses the P2 M Ground Theory Heights  Heights Torsion Equidistribution eventually ncard inter lt bf0ee8fe8ce5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L132-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L132-L200

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution

theorem P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eventually_ncard_inter_lt_bf0ee8fe8ce5 {n : ℕ} (Z : Set (Fin n → AddCircle (1 : ℝ)))
    (hZ : IsClosed Z) (hZ0 : volume Z = 0) :
    ∀ᶠ m : ℕ in atTop, ((torusTorsion n m ∩ Z).ncard : ℝ) * 12 < (m : ℝ) ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TorsionEquidistribution».«eventually_ncard_inter_lt» := P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eventually_ncard_inter_lt_bf0ee8fe8ce5
