-- Prove2me | Theorems.hex_c4.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_injOn_432280fa1778
-- name    : P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_injOn_432280fa1778
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:30.459511+00:00
-- url     : https://prove2.me/theorems/c44f339a-be42-51ef-af03-b690e57ec57f
-- title:
--   P2 M Ground Theory Heights  Heights Torsion Equidistribution grid Point inj On 432280fa1778: P2 M Ground Theory Heights  Heights Torsion Equidistribution grid Point inj On 432280fa1778
-- statement:
--   The P2 M Ground Theory Heights  Heights Torsion Equidistribution grid Point inj On 432280fa1778 construction uses the P2 M Ground Theory Heights  Heights Torsion Equidistribution grid Point inj On 432280fa1778 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L98-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L98-L120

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

theorem P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_injOn_432280fa1778 {n m : ℕ} (hm : 0 < m) {W : Fin n → Finset ℤ}
    (hW : ∀ i, ∀ a ∈ W i, ∀ b ∈ W i, |a - b| < m) :
    InjOn (gridPoint n m) (Fintype.piFinset W : Set (Fin n → ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TorsionEquidistribution».«gridPoint_injOn» := P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_injOn_432280fa1778
