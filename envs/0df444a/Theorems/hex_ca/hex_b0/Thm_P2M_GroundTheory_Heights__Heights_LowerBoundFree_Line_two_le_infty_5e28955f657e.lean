-- Prove2me | Theorems.hex_ca.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_two_le_infty_5e28955f657e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_two_le_infty_5e28955f657e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:31:56.853862+00:00
-- url     : https://prove2.me/theorems/cab05dae-634c-5c45-8d0f-6ce384959e5a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line two le infty 5e28955f657e: P2 M Ground Theory Heights  Heights Lower Bound Free Line two le infty 5e28955f657e
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line two le infty 5e28955f657e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line two le infty 5e28955f657e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/JointExample.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/JointExample.lean#L31-L32

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open scoped ContDiff
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GroundTheory.Heights₂.Heights (CP)
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi (phi sqSum)
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
omit II hII

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_two_le_infty_5e28955f657e : (2 : WithTop ℕ∞) ≤ ∞ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«two_le_infty» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_two_le_infty_5e28955f657e
