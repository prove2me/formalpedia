-- Prove2me | Theorems.hex_72.hex_39.Thm_P2M_GlobalTheory_T_mem_subfield_of_forall_ringEquiv_fixed_of_isAlgClosed__c7fd49231ce8
-- name    : P2M_GlobalTheory_T_mem_subfield_of_forall_ringEquiv_fixed_of_isAlgClosed__c7fd49231ce8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:22:58.972293+00:00
-- url     : https://prove2.me/theorems/723919c1-f430-5ce4-b66d-98ad7243f610
-- title:
--   P2 M Global Theory T mem subfield of forall ring Equiv fixed of is Alg Closed  c7fd49231ce8: P2 M Global Theory T mem subfield of forall ring Equiv fixed of is Alg Closed  c7fd49231ce8
-- statement:
--   The P2 M Global Theory T mem subfield of forall ring Equiv fixed of is Alg Closed  c7fd49231ce8 construction uses the P2 M Global Theory T mem subfield of forall ring Equiv fixed of is Alg Closed  c7fd49231ce8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAlStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAlStatement.lean#L10-L11

import Mathlib
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAl
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_3c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAlStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_mem_subfield_of_forall_ringEquiv_fixed_of_isAlgClosed__c7fd49231ce8 : ∀ (K : Type) [Field K] [IsAlgClosed K] (k₀ : Subfield K), IsAlgClosed k₀ → ∀ x : K, (∀ σ : K ≃+* K, (∀ a ∈ k₀, σ a = a) → σ x = x) → x ∈ k₀ := by sorry

alias «GlobalTheory».«T».«mem_subfield_of_forall_ringEquiv_fixed_of_isAlgClosed'» := P2M_GlobalTheory_T_mem_subfield_of_forall_ringEquiv_fixed_of_isAlgClosed__c7fd49231ce8
