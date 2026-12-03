-- Prove2me | Theorems.hex_93.hex_e4.Thm_GlobalTheory_PsiCoordLocal_exists_chart_top
-- name    : GlobalTheory.PsiCoordLocal.exists_chart_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:11:21.72598+00:00
-- url     : https://prove2.me/theorems/93e4fed4-e60b-5e74-8e81-ca9f3be0de87
-- title:
--   Psi Coord Local: exists chart top
-- statement:
--   The Psi Coord Local construction uses the exists chart top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/PsiCoordExistsUniqueUpToUnitLocal.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/PsiCoordExistsUniqueUpToUnitLocal.lean#L130-L133

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Theorems.hex_93.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_exists_chart_top
import Theorems.hex_95.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_chart_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PsiCoordLocal
variable {R : Type} [CommRing R] [IsDomain R]
variable (D : DegPre R) (χ : D.X)
variable {D χ}

theorem GlobalTheory.PsiCoordLocal.exists_chart_top [IsLocalRing R] (D : DegPre R) (χ : D.X) :
    ∃ j : PUnit → D.P.L.ι, (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ (D.c χ).left ⁻¹ᵁ D.P.L.U (j PUnit.unit) := by sorry
