-- Prove2me | Theorems.hex_82.hex_b6.Thm_GroundTheory_Automorphic_RightCosetSpace_mk_mul_of_mem
-- name    : GroundTheory.Automorphic.RightCosetSpace.mk_mul_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:29.74243+00:00
-- url     : https://prove2.me/theorems/82b6fae3-ed73-4ea2-bc2c-f9bccd8239a3
-- title:
--   Right Coset Space: mk mul of mem
-- statement:
--   The Right Coset Space construction uses the mk mul of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L41-L42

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

theorem GroundTheory.Automorphic.RightCosetSpace.mk_mul_of_mem {γ : G} (hγ : γ ∈ Γ) (g : G) : mk Γ (γ * g) = mk Γ g := by sorry
