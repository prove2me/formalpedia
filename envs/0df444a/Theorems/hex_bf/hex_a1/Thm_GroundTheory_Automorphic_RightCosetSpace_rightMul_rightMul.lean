-- Prove2me | Theorems.hex_bf.hex_a1.Thm_GroundTheory_Automorphic_RightCosetSpace_rightMul_rightMul
-- name    : GroundTheory.Automorphic.RightCosetSpace.rightMul_rightMul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:47:03.480731+00:00
-- url     : https://prove2.me/theorems/bfa19f57-f71b-531c-99ae-130229e890f2
-- title:
--   Right Coset Space: right Mul right Mul
-- statement:
--   The Right Coset Space construction uses the right Mul right Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L76-L79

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

theorem GroundTheory.Automorphic.RightCosetSpace.rightMul_rightMul (g h : G) (x : RightCosetSpace Γ) :
    rightMul Γ h (rightMul Γ g x) = rightMul Γ (g * h) x := by sorry
