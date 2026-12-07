-- Prove2me | Theorems.hex_5a.hex_e1.Thm_PositivityTheory_ThKF0_weil_rep_rapid_decay_height
-- name    : PositivityTheory.ThKF0.weil_rep_rapid_decay_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:33.52099+00:00
-- url     : https://prove2.me/theorems/5ae13eb3-bc9a-5327-a92d-546bab9b52c8
-- title:
--   Th KF0: weil rep rapid decay height
-- statement:
--   The Th KF0 construction uses the weil rep rapid decay height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/WeilRepresentationPointwiseArchimedeanDecayBound.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/WeilRepresentationPointwiseArchimedeanDecayBound.lean#L12-L15

import Definitions.hex_22.hex_e4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFinal
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
import Definitions.hex_bc.hex_dc.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSob
import Definitions.hex_a3.hex_19.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowTr
import Definitions.hex_97.hex_50.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepresentationPointwiseArchimedeanDecayBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical

theorem PositivityTheory.ThKF0.weil_rep_rapid_decay_height : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ Φ ∈ schA F (Fin n × Fin d), ∀ N : ℕ, ∃ (C : ℝ) (k : ℕ), ∀ g h (x : Fin n × Fin d → AF F),
    ‖om (g, h) Φ x‖ * (1 + ‖fun i => evI F (x i)‖) ^ N ≤ C * ((ht g : ℝ) * ht h) ^ k := by sorry
