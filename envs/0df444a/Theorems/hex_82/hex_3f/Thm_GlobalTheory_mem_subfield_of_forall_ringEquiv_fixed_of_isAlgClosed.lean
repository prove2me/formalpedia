-- Prove2me | Theorems.hex_82.hex_3f.Thm_GlobalTheory_mem_subfield_of_forall_ringEquiv_fixed_of_isAlgClosed
-- name    : GlobalTheory.mem_subfield_of_forall_ringEquiv_fixed_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:09:24.485959+00:00
-- url     : https://prove2.me/theorems/823fbaca-3184-54e3-afd0-deaf385dda8a
-- title:
--   Global Theory: mem subfield of forall ring Equiv fixed of is Alg Closed
-- statement:
--   The Global Theory construction uses the mem subfield of forall ring Equiv fixed of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAl.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAl.lean#L12-L29

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_c2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemOfForallRingEquivFixed
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAl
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
open GlobalTheory

theorem GlobalTheory.mem_subfield_of_forall_ringEquiv_fixed_of_isAlgClosed :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (k₀ : Subfield K), IsAlgClosed k₀ → ∀ x : K,
      (∀ σ : K ≃+* K, (∀ a ∈ k₀, σ a = a) → σ x = x) → x ∈ k₀ := by sorry
