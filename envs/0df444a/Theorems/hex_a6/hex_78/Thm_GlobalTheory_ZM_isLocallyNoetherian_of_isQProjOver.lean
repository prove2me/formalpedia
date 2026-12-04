-- Prove2me | Theorems.hex_a6.hex_78.Thm_GlobalTheory_ZM_isLocallyNoetherian_of_isQProjOver
-- name    : GlobalTheory.ZM.isLocallyNoetherian_of_isQProjOver
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:44:09.848873+00:00
-- url     : https://prove2.me/theorems/a6785e9f-8653-5817-b20b-7cb4218689a5
-- title:
--   ZM: is Locally Noetherian of is QProj Over
-- statement:
--   The ZM construction uses the is Locally Noetherian of is QProj Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsLocallyNoetherianOfIsQProjOver.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsLocallyNoetherianOfIsQProjOver.lean#L16-L20

import Mathlib
import Definitions.hex_fc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEighthPowerPrincipalSiegelOfDenseStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_94.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsLocallyNoetherianOfIsQProjOver
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ZM

theorem GlobalTheory.ZM.isLocallyNoetherian_of_isQProjOver {R : Type} [CommRing R] [IsNoetherianRing R] {X : Scheme.{0}}
    {s : X ⟶ Sp R} (hs : IsQProjOver s) : IsLocallyNoetherian X := by sorry
