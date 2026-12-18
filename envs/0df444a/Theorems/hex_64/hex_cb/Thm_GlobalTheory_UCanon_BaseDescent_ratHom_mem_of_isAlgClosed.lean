-- Prove2me | Theorems.hex_64.hex_cb.Thm_GlobalTheory_UCanon_BaseDescent_ratHom_mem_of_isAlgClosed
-- name    : GlobalTheory.UCanon.BaseDescent.ratHom_mem_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:51:37.355667+00:00
-- url     : https://prove2.me/theorems/64cb4a3e-d303-560f-9475-0b30de8f3230
-- title:
--   Base Descent: rat Hom mem of is Alg Closed
-- statement:
--   The Base Descent construction uses the rat Hom mem of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyBaseValueMemDescendedPoint.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyBaseValueMemDescendedPoint.lean#L19-L31

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_3c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAlStatement
import Definitions.hex_74.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShimuraObjectPullbackCompCancelStatement
import Definitions.hex_4e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapFixingDescendedPointsSubfieldStatement
import Definitions.hex_03.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledLowerObjectGroupIdentificationStatement
import Definitions.hex_cc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledLowerObjectDescendsWithPointsSubfieldStatement
import Definitions.hex_7c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseValueMemDescendedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon GlobalTheory.UCanon.BaseDescent

theorem GlobalTheory.UCanon.BaseDescent.ratHom_mem_of_isAlgClosed : ∀ (K : Type) [Field K] (k₀ : Subfield K), IsAlgClosed k₀ → ∀ (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → ∀ (g : F →+* K) (x : F), g x ∈ k₀ := by sorry
