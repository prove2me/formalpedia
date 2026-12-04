-- Prove2me | Theorems.hex_a2.hex_2a.Thm_GlobalTheory_SiegDesc_siegPre_descends
-- name    : GlobalTheory.SiegDesc.siegPre_descends
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:37.750888+00:00
-- url     : https://prove2.me/theorems/a22a431f-af3e-5b68-ab75-bf361476f4e7
-- title:
--   Sieg Desc: sieg Pre descends
-- statement:
--   The Sieg Desc construction uses the sieg Pre descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelPrincipalObjectDescendsLargeSubfield.lean#L92-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelPrincipalObjectDescendsLargeSubfield.lean#L92-L158

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_94.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFinsetIsProjOverDescendsStatement
import Definitions.hex_73.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MorphismsDescendToLargeSubfieldStatement
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GrpObjDescendsToLargeSubfield
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleDescentToSubfieldStatement
import Definitions.hex_55.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalOfFieldExtension
import Definitions.hex_a9.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelObjectOfDescendedDataStatement
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrincipalObjectDescendsLargeSubfield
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.SiegDesc

theorem GlobalTheory.SiegDesc.siegPre_descends : ∀ (h M : ℕ) (o : Type) [CommRing o] (ζ : o) (K : Type) [Field K] (K₀ : Subfield K) (s₀ : Sp K₀ ⟶ Sp o) (s : Sp K ⟶ Sp o) (c : SiegPre h M ζ s), s = spMap K₀.subtype ≫ s₀ → c.Principal → ∃ F : Finset K, ∀ (K₁ : Subfield K) (hK : K₀ ≤ K₁), (F : Set K) ⊆ K₁ → ∃ c₁ : SiegPre h M ζ (spMap (Subfield.inclusion hK) ≫ s₀), c₁.Principal ∧ SiegPB c c₁ (spMap K₁.subtype) := by sorry
