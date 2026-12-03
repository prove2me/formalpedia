-- Prove2me | Theorems.hex_76.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullExists_6dc500a4d4d8
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullExists_6dc500a4d4d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:19:08.685909+00:00
-- url     : https://prove2.me/theorems/761a06ca-eeeb-5f80-acc5-b360614bfb46
-- title:
--   P2 M Ground Theory Heights  Heights Inter pull Exists 6dc500a4d4d8: P2 M Ground Theory Heights  Heights Inter pull Exists 6dc500a4d4d8
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pull Exists 6dc500a4d4d8 construction uses the P2 M Ground Theory Heights  Heights Inter pull Exists 6dc500a4d4d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/TableDegreeThreeBase.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/TableDegreeThreeBase.lean#L41-L43

import Mathlib
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_61.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherTail
import Definitions.hex_64.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogFirstCoordinate
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {K' : Type*} [Fintype K'] {ι' : K' → Type*} [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_pullExists_6dc500a4d4d8 : PullExistsStatement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullExists» := P2M_GroundTheory_Heights__Heights_Inter_pullExists_6dc500a4d4d8
