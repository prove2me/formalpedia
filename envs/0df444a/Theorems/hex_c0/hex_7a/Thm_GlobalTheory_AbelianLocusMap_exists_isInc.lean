-- Prove2me | Theorems.hex_c0.hex_7a.Thm_GlobalTheory_AbelianLocusMap_exists_isInc
-- name    : GlobalTheory.AbelianLocusMap.exists_isInc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:10:18.301642+00:00
-- url     : https://prove2.me/theorems/c07a49df-72ed-5462-8c9f-5940c0723a27
-- title:
--   Abelian Locus Map: exists is Inc
-- statement:
--   The Abelian Locus Map construction uses the exists is Inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteLiftRestrict.lean#L144-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteLiftRestrict.lean#L144-L163

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteLiftRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.AbelianLocusMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.AbelianLocusMap.exists_isInc {O : Type} [CommRing O] (i : O →+* ℂ) (hi : Function.Injective i) {S S' A A' : ℕ}
    (b₀ : RZ H S A →+* O) (b₁ : RZ H S' A' →+* O) (h₀ : IsInc (RZ H S A).subtype i b₀)
    (h₁ : IsInc (RZ H S' A').subtype i b₁) : ∃ b : RZ H S A' →+* O, IsInc (RZ H S A').subtype i b := by sorry
