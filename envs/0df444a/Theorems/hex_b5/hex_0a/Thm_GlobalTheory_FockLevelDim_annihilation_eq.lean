-- Prove2me | Theorems.hex_b5.hex_0a.Thm_GlobalTheory_FockLevelDim_annihilation_eq
-- name    : GlobalTheory.FockLevelDim.annihilation_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:58:21.067032+00:00
-- url     : https://prove2.me/theorems/b50aa416-4895-563e-8a21-8a600912471e
-- title:
--   Fock Level Dim: annihilation eq
-- statement:
--   The Fock Level Dim construction uses the annihilation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDimensionalThetaFunctionsLevelFockDegree.lean#L114-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDimensionalThetaFunctionsLevelFockDegree.lean#L114-L142

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimensionalThetaFunctionsLevelFockDegree
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FockLevelDim
open Complex
open scoped Real Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum NumberField
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}

theorem GlobalTheory.FockLevelDim.annihilation_eq (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) {κ : Type}
    (b : Module.Basis κ ℝ (Fin T.rank → Fin S.rank → ℂ)) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hv : ∀ τ k, annih (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) (b k) f = 0) (w : WO S T) (x : RW T S) :
    fderiv ℝ (fun z : RW T S => f (w + iotaW σ T S z)) 0 x +
        I * fderiv ℝ (fun z : RW T S => f (w + iotaW σ T S z)) 0 (GlobalTheory.VacUnique.jO S T sS sT x) =
      π * I * (omO S T (piW θ T S w) x + I * omO S T (piW θ T S w) (GlobalTheory.VacUnique.jO S T sS sT x)) * f w := by sorry
