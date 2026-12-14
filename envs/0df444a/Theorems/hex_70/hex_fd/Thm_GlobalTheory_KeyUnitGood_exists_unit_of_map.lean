-- Prove2me | Theorems.hex_70.hex_fd.Thm_GlobalTheory_KeyUnitGood_exists_unit_of_map
-- name    : GlobalTheory.KeyUnitGood.exists_unit_of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:48:38.494485+00:00
-- url     : https://prove2.me/theorems/70fdf598-cf3f-5a3d-b0c9-ce69694d6265
-- title:
--   Key Unit Good: exists unit of map
-- statement:
--   The Key Unit Good construction uses the exists unit of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitThetaKeyScalarGoodReductionChart.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitThetaKeyScalarGoodReductionChart.lean#L21-L31

import Mathlib
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_39.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperRelAmpleOfSystem
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AppLEEqIffStalk
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsProperSemiAbelianTripleOfAbelianLocusEqUniv
import Definitions.hex_dc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrincipallyPolarizedCMExtensionDvr
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitThetaKeyScalarGoodReductionChart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.KeyUnitModels
open GlobalTheory.LocM (KeyAt)
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries
open GlobalTheory GlobalTheory.KeyUnitGood

theorem GlobalTheory.KeyUnitGood.exists_unit_of_map {R K A B : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing A] [Field B] [Algebra A B] [IsFractionRing A B] (e : R →+* A)
    [IsLocalHom e] (la : K →+* B) (hla : ∀ r, la (algebraMap R K r) = algebraMap A B (e r)) (x : K) (u : Aˣ)
    (hx : la x = algebraMap A B u) : ∃ v : Rˣ, x = algebraMap R K v := by sorry
