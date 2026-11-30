-- Prove2me | Theorems.hex_67.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_length_localized_eq_6dea02417ee9
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_length_localized_eq_6dea02417ee9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:16.585127+00:00
-- url     : https://prove2.me/theorems/670c4311-fc83-5e7c-8901-448f63a508a3
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Horizontal length localized eq 6dea02417ee9: P2 M Ground Theory Heights  Heights Stacked Graph Horizontal length localized eq 6dea02417ee9
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Horizontal length localized eq 6dea02417ee9 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Horizontal length localized eq 6dea02417ee9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L22-L54

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal

theorem P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_length_localized_eq_6dea02417ee9 {A : Type*} [CommRing A] {I J W : Ideal A} [W.IsPrime] (hIJ : I ≤ J)
    {s : A} (hs : s ∉ W) (hsJ : ∀ x ∈ J, s * x ∈ I) :
    Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl (A ⧸ I)) =
      Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl (A ⧸ J)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphHorizontal».«length_localized_eq» := P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_length_localized_eq_6dea02417ee9
