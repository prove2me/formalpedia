-- Prove2me | Theorems.hex_4c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_inv_e1009bc10324
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_inv_e1009bc10324
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:02:11.221862+00:00
-- url     : https://prove2.me/theorems/4c8b0f47-2747-4f93-97dc-656c35e5de7f
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diag RAux is Smooth Herm inv e1009bc10324: P2 M Ground Theory Heights  Heights Inter Diag RAux is Smooth Herm inv e1009bc10324
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diag RAux is Smooth Herm inv e1009bc10324 construction uses the P2 M Ground Theory Heights  Heights Inter Diag RAux is Smooth Herm inv e1009bc10324 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PRFormula.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PRFormula.lean#L122-L127

import Mathlib
import Definitions.hex_91.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagR
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Inter.DiagRAux
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_inv_e1009bc10324 {A : HermLine ι} (hA : IsSmoothHerm A) : IsSmoothHerm (hermZpow A (-1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagRAux».«isSmoothHerm_inv» := P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_inv_e1009bc10324
