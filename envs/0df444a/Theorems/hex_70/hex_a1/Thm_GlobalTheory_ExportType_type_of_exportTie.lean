-- Prove2me | Theorems.hex_70.hex_a1.Thm_GlobalTheory_ExportType_type_of_exportTie
-- name    : GlobalTheory.ExportType.type_of_exportTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:36.020715+00:00
-- url     : https://prove2.me/theorems/70a17d72-b227-5035-bf9a-3c082a313162
-- title:
--   Export Type: type of export Tie
-- statement:
--   The Export Type construction uses the type of export Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLevelTypeFormsOfUniversalCoeffReading.lean#L464-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLevelTypeFormsOfUniversalCoeffReading.lean#L464-L473

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenPlacesAdmissibleGoodSetup
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_72.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevel
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLevelTypeFormsOfUniversalCoeffReading
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF Vc Wc)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
variable {D : D7} {S T : HSp D}
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.SeriesTie Formalism.IndefR.Links
open Formalism.MainNotions.IntegralHeckeForms (Fm0 ExpDat)
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T₀ : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T₀ D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {Rl : RealDat3 D A3 Ks} {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd} {Sr : NX.RatDat D.ntw} {YS : NX.NExpRealS Rl cG Sr}
  {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec}

theorem GlobalTheory.ExportType.type_of_exportTie (Z : ExportTie YS v₀) (hU : Rl.toRealDat.LUnif) (hW : Rl.toRealDat.models_HW) :
    (∀ E : ExpDat D.nexp, GlobalTheory.TwAll.TypeKept E) ∧ UnivTyped D.nexp ∧
    (∀ i (j : Fin D.R.m) b Q M h P a x, Disjoint Q (D.ntw.S0 i) → Z.rd i j b x = Z.ρ.xi i j b D.nexp Q M h P a →
      x ∈ Fm0 D.nexp i ((j : ℕ) + 1) b) ∧
    ∀ i, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b (d : D.nexp.Dat i j b), D.nexp.th i j b d ∈ Fm0 D.nexp i j b := by sorry
