-- Prove2me | Theorems.hex_67.hex_e5.Thm_GlobalTheory_LieFock_lift_quad
-- name    : GlobalTheory.LieFock.lift_quad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:24:29.80748+00:00
-- url     : https://prove2.me/theorems/67e5a338-de8f-5a01-979d-2fc0c8b053c9
-- title:
--   Lie Fock: lift quad
-- statement:
--   The Lie Fock construction uses the lift quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulNonsingInvCancelRightGram.lean#L466-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulNonsingInvCancelRightGram.lean#L466-L475

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators Complex
open scoped Classical Real ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D} (A : Fr V) (B : Fr W)
variable {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D}

theorem GlobalTheory.LieFock.lift_quad {M N ι κ : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Fintype ι]
    [DecidableEq ι] [Fintype κ] (E : M →ₗ[ℂ] N) (r l : ι → κ → Module.End ℂ M) (R L : ι → κ → Module.End ℂ N)
    (hr : ∀ i j P, E (r i j P) = R i j (E P)) (hl : ∀ i j P, E (l i j P) = L i j (E P)) (Y : Matrix ι ι ℂ) (P : M) :
    E ((∑ i, ∑ k, Y i k • ∑ j, (r i j * l k j + if i = k then (1 / 2 : ℂ) • 1 else 0)) P) =
      (∑ i, ∑ k, Y i k • ∑ j, R i j * L k j) (E P) +
        (∑ i, ∑ k, Y i k * ∑ _j : κ, if i = k then (1 / 2 : ℂ) else 0) • E P := by sorry
