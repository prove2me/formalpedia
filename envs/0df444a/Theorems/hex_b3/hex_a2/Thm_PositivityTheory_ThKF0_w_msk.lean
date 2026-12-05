-- Prove2me | Theorems.hex_b3.hex_a2.Thm_PositivityTheory_ThKF0_w_msk
-- name    : PositivityTheory.ThKF0.w_msk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:25:16.886609+00:00
-- url     : https://prove2.me/theorems/b3a25ff4-f6de-5d43-ab77-c6caeed57577
-- title:
--   Th KF0: w msk
-- statement:
--   The Th KF0 construction uses the w msk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L129-L134

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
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

theorem PositivityTheory.ThKF0.w_msk {α β α' β' S : Type} [CommRing S] [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] {Q : Matrix α' α S}
    {Q' : Matrix β' β S} {A : Matrix α α S} {A' : Matrix β β S} {m : Matrix α' α' S} {m' : Matrix β' β' S}
    (h : Q * A = m * Q) (h' : Q' * A' = m' * Q')
    (z : Matrix α β S) : Q * (A * z * A'ᵀ) * Q'ᵀ = m * (Q * z * Q'ᵀ) * m'ᵀ := by sorry
