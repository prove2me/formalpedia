-- Prove2me | Theorems.hex_bb.hex_27.Thm_GlobalTheory_Cartier_formOf_eq_ratio_smul
-- name    : GlobalTheory.Cartier.formOf_eq_ratio_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:27:54.73927+00:00
-- url     : https://prove2.me/theorems/bb27959f-56b8-55a6-a112-c12ef5e29af2
-- title:
--   Cartier: form Of eq ratio smul
-- statement:
--   The Cartier construction uses the form Of eq ratio smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsEqnIffGeneratesAtInv.lean#L948-L955
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsEqnIffGeneratesAtInv.lean#L948-L955

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Cartier
variable {X : Scheme.{0}} [IsIntegral X]
open CartierDiv
variable {D E : CartierDiv X} {L M : LB X} {r : L.ι → X.functionFieldˣ} {r' : M.ι → X.functionFieldˣ}
open TopForm
variable {k : Type} [CommRing k] (p : X ⟶ Sp k) (d : ℕ)
variable {p d}

theorem GlobalTheory.Cartier.formOf_eq_ratio_smul {U U' : X.Opens} (h : genericPoint X ∈ U) (h' : genericPoint X ∈ U')
    {ω : FormsOn p d U} {ω' : FormsOn p d U'} (hω : IsFrame ω) (hω' : IsFrame ω') :
    formOf U' h' ω' = fnOf (U ⊓ U') (memInf h h') (hω.ratio hω').val • formOf U h ω := by sorry
