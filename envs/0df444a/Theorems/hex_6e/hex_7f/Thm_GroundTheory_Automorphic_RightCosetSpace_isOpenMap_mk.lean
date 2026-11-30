-- Prove2me | Theorems.hex_6e.hex_7f.Thm_GroundTheory_Automorphic_RightCosetSpace_isOpenMap_mk
-- name    : GroundTheory.Automorphic.RightCosetSpace.isOpenMap_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:45.510367+00:00
-- url     : https://prove2.me/theorems/6e7f27ad-3f05-4d26-9edc-aa1609814c06
-- title:
--   Right Coset Space: is Open Map mk
-- statement:
--   The Right Coset Space construction uses the is Open Map mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L92-L93

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
open GroundTheory.Automorphic.RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.Automorphic.RightCosetSpace.isOpenMap_mk : IsOpenMap (mk Γ) := by sorry
