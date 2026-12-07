-- Prove2me | Theorems.hex_70.hex_d1.Thm_PositivityTheory_ThKF0_LineCore_test
-- name    : PositivityTheory.ThKF0.LineCore.test
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:55.489632+00:00
-- url     : https://prove2.me/theorems/70d1e191-f0ce-5b3e-9632-0d83ddefe6e7
-- title:
--   Line Core: test
-- statement:
--   The Line Core construction uses the test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LineCore.lean#L106-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LineCore.lean#L106-L230

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_bb.hex_43.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_Imports
import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagAlg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Definitions.hex_cc.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariantStatement
import Definitions.hex_59.hex_b7.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LineCore
import Theorems.hex_f4.hex_89.Thm_PositivityTheory_ThKF0_FinLine_test

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.LineCore
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
variable {P b : Matrix κ κ (AF F)}

theorem PositivityTheory.ThKF0.LineCore.test (hR : RealTest) (hψ : IsStd ψ) (hP : P * P = P) (hb : bᵀ = b) :
    ∃ Φ₀ ∈ schA F κ, ∀ l ∈ (adeleClass F).adm κ,
      (∀ x, ∀ φ ∈ schA F κ, l (schr ψ (P *ᵥ x, (b * P) *ᵥ x) φ) = l φ) →
      (∀ y, ∀ φ ∈ schA F κ, l (schr ψ (0, (1 - P)ᵀ *ᵥ y) φ) = l φ) → l Φ₀ = 0 → ∀ φ ∈ schA F κ, l φ = 0 := by sorry
