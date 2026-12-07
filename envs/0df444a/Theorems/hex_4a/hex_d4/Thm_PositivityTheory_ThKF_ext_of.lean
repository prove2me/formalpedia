-- Prove2me | Theorems.hex_4a.hex_d4.Thm_PositivityTheory_ThKF_ext_of
-- name    : PositivityTheory.ThKF.ext_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:36:27.694425+00:00
-- url     : https://prove2.me/theorems/4ad403cb-901b-544a-ad0b-abe1d74cac85
-- title:
--   Th KF: ext of
-- statement:
--   The Th KF construction uses the ext of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsPureML.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsPureML.lean#L95-L98

import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF.ext_of {w φ : ∀ v : Pl F, (κ → Fv F v) → ℂ} {T : Finset (Pl F)} (h : ∀ v ∉ T, φ v = w v) :
    ext w T (fun v => φ v) = φ := by sorry
