-- Prove2me | Theorems.hex_b8.hex_17.Thm_PositivityTheory_ThKF0_w_mul
-- name    : PositivityTheory.ThKF0.w_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:25:13.548898+00:00
-- url     : https://prove2.me/theorems/b81753c4-22e5-5a07-aee9-751608633d67
-- title:
--   Th KF0: w mul
-- statement:
--   The Th KF0 construction uses the w mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L124-L127

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_46.hex_15.Thm_PI_TailWork_w_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}

theorem PositivityTheory.ThKF0.w_mul {α β α' β' a b S : Type} [CommRing S] [Fintype α] [Fintype β] [Fintype a] [Fintype b] (Q : Matrix α' α S)
    (Q' : Matrix β' β S) (A : Matrix α a S) (A' : Matrix β b S) (z : Matrix a b S) :
    Q * (A * z * A'ᵀ) * Q'ᵀ = Q * A * z * (Q' * A')ᵀ := by sorry
