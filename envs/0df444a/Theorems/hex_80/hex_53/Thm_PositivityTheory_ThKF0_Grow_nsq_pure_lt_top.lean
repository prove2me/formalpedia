-- Prove2me | Theorems.hex_80.hex_53.Thm_PositivityTheory_ThKF0_Grow_nsq_pure_lt_top
-- name    : PositivityTheory.ThKF0.Grow.nsq_pure_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:43:04.513626+00:00
-- url     : https://prove2.me/theorems/80534471-421d-553a-be8b-a45eaa8dc52f
-- title:
--   Grow: nsq pure lt top
-- statement:
--   The Grow construction uses the nsq pure lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L22-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L22-L62

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.Grow.nsq_pure_lt_top {μ : @Measure (κ → AF F) (borel _)} (hμ : IsHaar μ) {u : V F κ → ℂ} (hu : Continuous u)
    (hu2 : ∫⁻ z, ‖u z‖ₑ ^ 2 < ⊤) {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) : nsq μ (pureA F u g) < ⊤ := by sorry
