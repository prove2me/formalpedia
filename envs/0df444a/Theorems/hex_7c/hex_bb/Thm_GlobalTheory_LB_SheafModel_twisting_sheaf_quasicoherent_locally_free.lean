-- Prove2me | Theorems.hex_7c.hex_bb.Thm_GlobalTheory_LB_SheafModel_twisting_sheaf_quasicoherent_locally_free
-- name    : GlobalTheory.LB.SheafModel.twisting_sheaf_quasicoherent_locally_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:23:24.828238+00:00
-- url     : https://prove2.me/theorems/7cbbf6da-ce55-55bc-b9d7-8a1107dd1daf
-- title:
--   Sheaf Model: twisting sheaf quasicoherent locally free
-- statement:
--   The Sheaf Model construction uses the twisting sheaf quasicoherent locally free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TwistingSheafQuasicoherentLocallyFree.lean#L126-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TwistingSheafQuasicoherentLocallyFree.lean#L126-L127

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LB GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}
open GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] [IsDomain R]
omit [IsDomain R]

theorem GlobalTheory.LB.SheafModel.twisting_sheaf_quasicoherent_locally_free : (toMod (O1 R 1)).IsQuasicoherent ∧ (toMod (O1 R 1)).IsLocallyFree := by sorry
