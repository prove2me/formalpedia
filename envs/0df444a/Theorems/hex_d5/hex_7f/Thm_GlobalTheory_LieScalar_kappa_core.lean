-- Prove2me | Theorems.hex_d5.hex_7f.Thm_GlobalTheory_LieScalar_kappa_core
-- name    : GlobalTheory.LieScalar.kappa_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:03:14.230467+00:00
-- url     : https://prove2.me/theorems/d57f871e-7240-5537-9456-05f2c2e674b2
-- title:
--   Lie Scalar: kappa core
-- statement:
--   The Lie Scalar construction uses the kappa core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LieActionFockOperatorsScalarsTrace.lean#L422-L571
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LieActionFockOperatorsScalarsTrace.lean#L422-L571

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LieFock
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LieScalar
open scoped Classical
variable {D : D7} {V W : HSp D} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
local notation "cc" => MvPolynomial.constantCoeff

theorem GlobalTheory.LieScalar.kappa_core {U : HSp D} {ι' : Type} (hθ : IsInfFam θ) (hω : IsWeilDatumO ψ V W χS χT ω)
    (ι : GA D U →* GA D V × GA D W) (hι : Continuous ι)
    (hgen : ∀ τ', ∀ X ∈ lieAt U τ', ∀ f, IsThetaFunO ψ V W f → ∃ G, IsThetaFunO ψ V W G ∧
      ∀ p z, HasDerivAt (fun t : ℝ => ω (p * ι (oneP θ U τ' X t)) f z) (ω p G z) 0)
    (C : Fr U) (τ : D.what₂.Tau) (E : MvPolynomial ι' ℂ →ₗ[ℂ] (WO V W → ℂ)) (hE : ∀ P, IsThetaFunO ψ V W (E P))
    (hinj : Function.Injective E) (Q : Matrix (Fin U.rank) (Fin U.rank) ℂ → Module.End ℂ (MvPolynomial ι' ℂ))
    (hQ : ∀ X Y, Q (X + Y) = Q X + Q Y) (κ : Matrix (Fin U.rank) (Fin U.rank) ℂ → ℂ)
    (hD : ∀ X ∈ lieAt U τ, ∀ P z, HasDerivAt (fun t : ℝ => ω (ι (oneP θ U τ X t)) (E P) z)
      (E (Q X P + κ X • P) z) 0)
    (x : Bool → ℤ) (sub : Matrix (Fin U.rank) (Fin U.rank) ℂ → MvPolynomial ι' ℂ →ₐ[ℂ] MvPolynomial ι' ℂ)
    (hsub : ∀ h R, cc (sub h R) = cc R)
    (hK : ∀ h ∈ Formalism.REAL.Kset (C.ε τ), ∀ P, ω (ι (C.elt θ τ h)) (E P) =
      (signBlockDeterminant (C.ε τ) true h ^ x true * signBlockDeterminant (C.ε τ) false h ^ x false) • E (sub h P))
    (X : Matrix (Fin U.rank) (Fin U.rank) ℂ) (hX : X ∈ lieAt U τ) :
    κ X = ∑ j, (C.fr τ * X * (C.fr τ)⁻¹) j j * (x (C.ε τ j) : ℂ) - cc (Q X 1) := by sorry
