-- Prove2me | Theorems.hex_d5.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_imageZ_isRelevant_35c80f2539ab
-- name    : P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_imageZ_isRelevant_35c80f2539ab
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:29:50.330427+00:00
-- url     : https://prove2.me/theorems/d5efe475-8fe3-5fad-b387-6fe7b195c8b2
-- title:
--   P2 M Ground Theory Heights  Heights Inter Centre Over W image Z is Relevant 35c80f2539ab: P2 M Ground Theory Heights  Heights Inter Centre Over W image Z is Relevant 35c80f2539ab
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Centre Over W image Z is Relevant 35c80f2539ab construction uses the P2 M Ground Theory Heights  Heights Inter Centre Over W image Z is Relevant 35c80f2539ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PCentreOverW.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PCentreOverW.lean#L19-L28

import Mathlib
import Definitions.hex_5a.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StCentreOverW
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PCentreOverW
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 PullbackElimination
open GroundTheory.Heights₂.Heights.Inter.CentreOverW
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K'] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_imageZ_isRelevant_35c80f2539ab {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} (hv : IsBlockMap κ v)
    {y : Ideal (MRing ι')} (hy : IsRelevant y) : IsRelevant (imageZ v y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«CentreOverW».«imageZ_isRelevant» := P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_imageZ_isRelevant_35c80f2539ab
