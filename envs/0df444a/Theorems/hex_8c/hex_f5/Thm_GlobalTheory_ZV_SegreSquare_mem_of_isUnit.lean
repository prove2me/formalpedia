-- Prove2me | Theorems.hex_8c.hex_f5.Thm_GlobalTheory_ZV_SegreSquare_mem_of_isUnit
-- name    : GlobalTheory.ZV.SegreSquare.mem_of_isUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:25:16.95832+00:00
-- url     : https://prove2.me/theorems/8cf5bb69-53e4-4a6a-8573-8feac3f8485a
-- title:
--   Segre Square: mem of is Unit
-- statement:
--   The Segre Square construction uses the mem of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/VampIsoOfSegreCoordinates.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/VampIsoOfSegreCoordinates.lean#L29-L32

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_27.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VampIsoOfSegreCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.SegreSquare
open GlobalTheory.SegreCoord
variable {X Y : Scheme.{0}} {σ τ : Type}

theorem GlobalTheory.ZV.SegreSquare.mem_of_isUnit {M : LB X} (s : M.Sec) (f : Y ⟶ X) (y : Y) {j : M.ι}
    (hj : f y ∈ M.U j) (h : IsUnit (gs f y _ (s.f j))) : f y ∈ Out.nonzeroLocus s := by sorry
