-- Prove2me | Theorems.hex_b1.hex_cb.Thm_GlobalTheory_UU_Weight_exists_expansion
-- name    : GlobalTheory.UU.Weight.exists_expansion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:05:33.839643+00:00
-- url     : https://prove2.me/theorems/b1cb2f8c-1594-5198-af66-dcf1e5f1a792
-- title:
--   Weight: exists expansion
-- statement:
--   The Weight construction uses the exists expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LineBundleSectionsTorusTorsionWeightSpaces.lean#L32-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LineBundleSectionsTorusTorsionWeightSpaces.lean#L32-L54

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_72.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ClassSubStructure
import Definitions.hex_d9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsConj
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionOverZero
import Definitions.hex_65.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DimEqAddFinrankOfKernel
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_e5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusTorsionToAbelianTorsionThetaActionStatement
import Definitions.hex_39.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourierJacobiExpansionOverFieldStatement
import Definitions.hex_d3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjectiveStatement
import Definitions.hex_2f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LineBundleSectionsTorusTorsionWeightSpaces
import Theorems.hex_3d.hex_7f.Thm_GlobalTheory_FieldBaseChange_exists_expansion
import Theorems.hex_2e.hex_dd.Thm_GlobalTheory_TorusGrading_exists_expansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Weight
open GlobalTheory.TorusExt GlobalTheory.ClassWeight

theorem GlobalTheory.UU.Weight.exists_expansion (hL : Laws) (hL₂ : Laws2) : AllPre fun {V} _ _ _ {D} {A} {_} _ _ U =>
    ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (k : ℕ), 1 ≤ k →
      ∃ S : ∀ α, SecA A F k →ₗ[F] CompMod D F k α,
        (∀ (v : SecA A F k) (s : Raw D F k), U.ExpF F k v.sec s ↔ s = fun α => (S α v).sec) ∧
        ∀ v, (∀ α, S α v = 0) → v = 0 := by sorry
