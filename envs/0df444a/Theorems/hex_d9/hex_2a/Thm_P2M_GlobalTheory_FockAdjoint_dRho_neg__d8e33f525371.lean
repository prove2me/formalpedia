-- Prove2me | Theorems.hex_d9.hex_2a.Thm_P2M_GlobalTheory_FockAdjoint_dRho_neg__d8e33f525371
-- name    : P2M_GlobalTheory_FockAdjoint_dRho_neg__d8e33f525371
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:20:11.575887+00:00
-- url     : https://prove2.me/theorems/d92aacda-a920-5901-92c6-457d3dc3de83
-- title:
--   P2 M Global Theory Fock Adjoint d Rho neg  d8e33f525371: P2 M Global Theory Fock Adjoint d Rho neg  d8e33f525371
-- statement:
--   The P2 M Global Theory Fock Adjoint d Rho neg  d8e33f525371 construction uses the P2 M Global Theory Fock Adjoint d Rho neg  d8e33f525371 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsConjAdjointPullbackBijection.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsConjAdjointPullbackBijection.lean#L124-L128

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacterStatement
import Definitions.hex_04.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_APlusComm
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.FockAdjoint
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}

theorem P2M_GlobalTheory_FockAdjoint_dRho_neg__d8e33f525371 (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {g : WO S T → ℂ} (hg : IsThetaFunO ψ S T g)
    (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    dRho (heisO ψ S T) θ τ (-z) g = -dRho (heisO ψ S T) θ τ z g := by sorry

alias «GlobalTheory».«FockAdjoint».«dRho_neg'» := P2M_GlobalTheory_FockAdjoint_dRho_neg__d8e33f525371
