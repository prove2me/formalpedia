-- Prove2me | Theorems.hex_a6.hex_e8.Thm_GlobalTheory_ArchLineAct_rho_tens
-- name    : GlobalTheory.ArchLineAct.rho_tens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:33:43.229601+00:00
-- url     : https://prove2.me/theorems/a6e8b727-34d2-50d2-aff7-a2fced890d56
-- title:
--   Arch Line Act: rho tens
-- statement:
--   The Arch Line Act construction uses the rho tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParameterWeilOperatorDerivative.lean#L195-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParameterWeilOperatorDerivative.lean#L195-L228

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwar
import Definitions.hex_70.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParameterWeilOperatorDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchLineAct
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ] {W : Type} [AddCommGroup W] [Module (AF F) W] {Bf : W → W → AF F}

theorem GlobalTheory.ArchLineAct.rho_tens {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (co : GlobalTheory.WeilM.Darboux Bf κ) (u : W)
    (p q : κ → mixedEmbedding.mixedSpace F) (hu : co.e u = (archLift p, archLift q))
    (φ : (κ → mixedEmbedding.mixedSpace F) → ℂ) (R : (κ → AF F) → ℂ)
    (hR : ∀ x z, At (evI F) z → R (x + z) = R x) :
    co.rho ψ u (tens (evI F) φ R) =
      tens (evI F) (GlobalTheory.GaussLine.heisFun (GlobalTheory.GaussLine.pairInf F κ) p q φ) R := by sorry
