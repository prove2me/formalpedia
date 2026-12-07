-- Prove2me | Theorems.hex_4e.hex_90.Thm_GlobalTheory_Mem_OneTuple_step
-- name    : GlobalTheory.Mem.OneTuple.step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:04:31.769225+00:00
-- url     : https://prove2.me/theorems/4e900cfe-179b-5523-88ae-e09d87855626
-- title:
--   One Tuple: step
-- statement:
--   The One Tuple construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneTupleRowsCuspFormsIsometricThetaLifts.lean#L254-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneTupleRowsCuspFormsIsometricThetaLifts.lean#L254-L320

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_db.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialFrameMapsBoundedStatement
import Definitions.hex_2e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllTInclTTprod
import Definitions.hex_aa.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosIsQuotInt
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerEqThetaKO
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTransportGroupsCuspFormsWeilDataIsometryStatement
import Definitions.hex_87.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneTupleRowsCuspFormsIsometricThetaLifts
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.OneTuple
variable {D : D7}

theorem GlobalTheory.Mem.OneTuple.step (hP : GlobalTheory.Published.CuspRapidDecay) {θ : InfF D} (hθ : IsInfFam θ) {ψ : AddChar (AF D.host.F) ℂ}
    (Wf : WeilFun D ψ) {V V' W W' : HSp D} (hV : V = V') {κ : GA D W ≃* GA D W'} (hκ : Moves W W' κ) (hW' : W'.SigOK)
    (hrk : V'.rank < W'.rank) {χS χT : IdC D} (hS : IsHC D χS) (hT : IsHC D χT)
    {om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} (hom : IsWeilDatumO ψ V W χS χT om)
    {SV SW : D.what₂.Tau → SPar} (MV : DSModel V SV) (MW : DSModel W SW) (JV : Set (GA D V)) (χV : GA D V → ℂ)
    (JW : Set (GA D W)) (χW : GA D W → ℂ) (CCs : Submodule ℂ (SmT MW →ₗ[ℂ] (GA D W → ℂ)))
    (hCC : CCs ≤ MultT θ MW JW χW) {νW : Measure (GA D W)} {𝓕W : Set (GA D W)} (hqW : IsQuot W νW 𝓕W)
    {νV : Measure (GA D V)} {𝓕V : Set (GA D V)} (hqV : IsQuot V νV 𝓕V)
    {pt : PolF D W.rank V.rank → (WO V W → ℂ)} (hpt : ∀ P, IsThetaFunO ψ V W (pt P))
    {It : PolF D W.rank V.rank →ₗ[ℂ] SmT MW →ₗ[ℂ] SmT MV} {io : CCs →ₗ[ℂ] MultT θ MV JV χV}
    (hio : Lift.IsIo νW 𝓕W (thetaKO om) pt It CCs (MultT θ MV JV χV) io)
    (φ : PolF D W.rank V.rank) (hφ : pt φ ≠ 0) (d : MV.Vec) (hd : ∀ τ, ‖(d τ : MV.H τ)‖ = 1) (d' : MW.Vec)
    (h1 : ellT MV (fun τ => (d τ : MV.H τ)) (inclT MV (It φ (PiTensorProduct.tprod ℂ d'))) = 1)
    {NV NW : Type} [NormedAddCommGroup NV] [InnerProductSpace ℂ NV] [NormedAddCommGroup NW] [InnerProductSpace ℂ NW]
    (ioN : NW →ₗ[ℂ] NV) (eV : NV →ₗ[ℂ] MultT θ MV JV χV) (eW : NW →ₗ[ℂ] CCs) {cV : ℝ} (hcV : 0 < cV)
    (hioN : ∀ x y, ⟪x, ioN y⟫_ℂ = (cV : ℂ) * ipT MV νV 𝓕V (io (eW y)).1 (eV x).1)
    (rowV : NV →ₗ[ℂ] CuspS θ V') (rowW : NW →ₗ[ℂ] CuspS θ W') {sV rV sW kV kW : ℝ} (hsV : 0 < sV) (hrV : 0 < rV)
    (hsW : 0 < sW) (hkV : 0 < kV) (hkW : 0 < kW)
    (hrowV : ∀ x g, (rowV x).1 g = (sV : ℂ) * (eV x).1 (PiTensorProduct.tprod ℂ d) ((castG hV).symm g))
    (hpairV : ∀ X ∈ MultT θ MV JV χV, ∀ (v : SmT MV) (x : NV),
      GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt V' rV
        (fun g => star (X v ((castG hV).symm g)) * (eV x).1 (PiTensorProduct.tprod ℂ d) ((castG hV).symm g))
        (ipT MV νV 𝓕V (eV x).1 X * star (ellT MV (fun τ => (d τ : MV.H τ)) (inclT MV v))))
    (hrowW : ∀ y h, (rowW y).1 h = (sW : ℂ) * ((eW y).1 : SmT MW →ₗ[ℂ] (GA D W → ℂ)) (PiTensorProduct.tprod ℂ d') (κ.symm h)) :
    ∃ Φ : ThS ψ W' V', Φ ≠ 0 ∧ ∀ y : NW, ∃ L : GA D V' → ℂ,
      (∀ g, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt W' kW (fun h => Wf.ker W' V' χT χS Φ h g * (rowW y).1 h) (L g)) ∧
      ∀ x : NV, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt V' kV (fun g => star (L g) * (rowV x).1 g) (inner ℂ (ioN y) x) := by sorry
