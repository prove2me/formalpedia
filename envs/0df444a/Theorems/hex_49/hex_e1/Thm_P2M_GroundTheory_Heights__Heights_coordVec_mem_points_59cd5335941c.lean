-- Prove2me | Theorems.hex_49.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_coordVec_mem_points_59cd5335941c
-- name    : P2M_GroundTheory_Heights__Heights_coordVec_mem_points_59cd5335941c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:15.395987+00:00
-- url     : https://prove2.me/theorems/49e1ad9d-bec6-49b1-9077-eabe44d2a997
-- title:
--   P2 M Ground Theory Heights  Heights coord Vec mem points 59cd5335941c: P2 M Ground Theory Heights  Heights coord Vec mem points 59cd5335941c
-- statement:
--   The P2 M Ground Theory Heights  Heights coord Vec mem points 59cd5335941c construction uses the P2 M Ground Theory Heights  Heights coord Vec mem points 59cd5335941c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L123-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L123-L133

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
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
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
omit [Fintype ι]

theorem P2M_GroundTheory_Heights__Heights_coordVec_mem_points_59cd5335941c {P : ArithVariety n} {x : Cone n (AlgebraicClosure ℚ)}
    (hx : x ∈ P.points (AlgebraicClosure ℚ)) : coordVec x ∈ P.points (coordField x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«coordVec_mem_points» := P2M_GroundTheory_Heights__Heights_coordVec_mem_points_59cd5335941c
