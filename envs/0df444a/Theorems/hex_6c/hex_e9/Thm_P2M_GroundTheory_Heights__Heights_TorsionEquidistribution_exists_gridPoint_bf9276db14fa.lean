-- Prove2me | Theorems.hex_6c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_exists_gridPoint_bf9276db14fa
-- name    : P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_exists_gridPoint_bf9276db14fa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:06:59.786987+00:00
-- url     : https://prove2.me/theorems/6ce9a3ad-6d22-4ead-bed5-9f5089dc5370
-- title:
--   P2 M Ground Theory Heights  Heights Torsion Equidistribution exists grid Point bf9276db14fa: P2 M Ground Theory Heights  Heights Torsion Equidistribution exists grid Point bf9276db14fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Torsion Equidistribution exists grid Point bf9276db14fa construction uses the P2 M Ground Theory Heights  Heights Torsion Equidistribution exists grid Point bf9276db14fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L71-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L71-L96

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

theorem P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_exists_gridPoint_bf9276db14fa {n m : ℕ} (hm : 0 < m) {x : Fin n → AddCircle (1 : ℝ)}
    (hx : x ∈ torusTorsion n m) :
    ∃ j ∈ Fintype.piFinset (fun _ : Fin n => Finset.Ico (0 : ℤ) m), gridPoint n m j = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TorsionEquidistribution».«exists_gridPoint» := P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_exists_gridPoint_bf9276db14fa
