-- Prove2me | Theorems.hex_bc.hex_ee.Thm_GlobalTheory_TrueTau_twN_noOff
-- name    : GlobalTheory.TrueTau.twN_noOff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:15:26.641076+00:00
-- url     : https://prove2.me/theorems/bcee384e-29c7-50d7-b77d-d36d53c11282
-- title:
--   True Tau: tw N no Off
-- statement:
--   The True Tau construction uses the tw N no Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistDataLowerBlockUniversalCharacter.lean#L206-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistDataLowerBlockUniversalCharacter.lean#L206-L206

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KeepSideBMtVPlaces
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBTies
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
import Definitions.hex_75.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDefiniteLevelRecharacterisedStatement
import Definitions.hex_a4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesOverRealSubfieldSplit
import Definitions.hex_1e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistDataLowerBlockUniversalCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.TrueTau
variable {D : D7} (E : NExpTied D)
  (τ' : ∀ i : D.ntw.Tw, ℕ → Bool → ∀ kv : (Σ k : Fin 2, D.nd.PlG k), (ZMod (D.host.g kv.1))ˣ →* (FractionRing (D.ntw.O i))ˣ)
variable (Mt : ∀ (i : D.ntw.Tw) (_ : ℕ) (_ : Bool) (k : ℕ) (_ : Finset (PlE D.host))
    (_ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ), Type)
  [∀ i j b k Q ψ, AddCommGroup (Mt i j b k Q ψ)] [∀ i j b k Q ψ, Module (FractionRing (D.ntw.Ok i k)) (Mt i j b k Q ψ)]
  [∀ i j b k Q ψ, Module (D.ntw.Ok i k) (Mt i j b k Q ψ)]
  [∀ i j b k Q ψ, IsScalarTower (D.ntw.Ok i k) (FractionRing (D.ntw.Ok i k)) (Mt i j b k Q ψ)]
  [∀ i j b k Q ψ, FiniteDimensional (FractionRing (D.ntw.Ok i k)) (Mt i j b k Q ψ)]
variable (nth' : NTh D.R D.host D.what₂ D.LL0 D.nd D.ntw (exN Mt))

theorem GlobalTheory.TrueTau.twN_noOff (h : GlobalTheory.HeightCounting.SerCopy.NoOff D) : GlobalTheory.HeightCounting.SerCopy.NoOff (twN Mt nth').toD7 := by sorry
