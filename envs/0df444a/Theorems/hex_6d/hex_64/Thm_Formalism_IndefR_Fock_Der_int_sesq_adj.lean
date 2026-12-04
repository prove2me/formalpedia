-- Prove2me | Theorems.hex_6d.hex_64.Thm_Formalism_IndefR_Fock_Der_int_sesq_adj
-- name    : Formalism.IndefR.Fock.Der.int_sesq_adj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:44:31.756537+00:00
-- url     : https://prove2.me/theorems/6d64dc46-9741-59cb-b86d-af4123189a62
-- title:
--   Der: int sesq adj
-- statement:
--   The Der construction uses the int sesq adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L318-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L318-L365

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
open Classical

theorem Formalism.IndefR.Fock.Der.int_sesq_adj (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) (hLine : LineAtExists D)
    {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {sS sT BS BT} {pS pT : D.what₂.Tau → ℕ}
    (hP : PairSetup ψ θ S T sS sT BS BT pS pT) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
    (hcov : IsCovolOne (ratL T S) μ 𝓕) :
    IsSesq {F | IsThetaFunO ψ S T F} (ipF μ 𝓕) ∧
    (∀ k F G, IsThetaFunO ψ S T F → IsThetaFunO ψ S T G →
      ipF μ 𝓕 (aPlusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT k F) G =
        ipF μ 𝓕 F (aMinusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT k G)) ∧
    (∀ k F G, IsThetaFunO ψ S T F → IsThetaFunO ψ S T G →
      ipF μ 𝓕 F (aPlusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT k G) =
        ipF μ 𝓕 (aMinusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT k F) G) := by sorry
