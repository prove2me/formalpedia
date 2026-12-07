-- Prove2me | Theorems.hex_c2.hex_83.Thm_PositivityTheory_ThKF0_LineCore_schr_pure
-- name    : PositivityTheory.ThKF0.LineCore.schr_pure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:57.216489+00:00
-- url     : https://prove2.me/theorems/c283240a-c449-5719-87a4-5d47cb975d42
-- title:
--   Line Core: schr pure
-- statement:
--   The Line Core construction uses the schr pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LineCore.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LineCore.lean#L57-L71

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_bb.hex_43.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_Imports
import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagAlg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Definitions.hex_cc.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariantStatement
import Definitions.hex_59.hex_b7.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LineCore
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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

theorem PositivityTheory.ThKF0.LineCore.schr_pure (hψ : IsStd ψ) (w : (κ → AF F) × (κ → AF F)) (f : (κ → mixedEmbedding.mixedSpace F) → ℂ)
    (g : (κ → Af F) → ℂ) : schr ψ w (pureA F f g) =
    pureA F (fun y => Complex.exp (2 * Real.pi * Complex.I *
        ((-tr (y ⬝ᵥ (q ∘ w.2)) + -tr ((q ∘ w.1) ⬝ᵥ (q ∘ w.2)) / 2 : ℝ) : ℂ)) * f (y + q ∘ w.1))
      (fun z => finChar ψ (z ⬝ᵥ (p2 ∘ w.2) + p2 (⅟(2 : AF F)) * ((p2 ∘ w.1) ⬝ᵥ (p2 ∘ w.2))) * g (z + p2 ∘ w.1)) := by sorry
