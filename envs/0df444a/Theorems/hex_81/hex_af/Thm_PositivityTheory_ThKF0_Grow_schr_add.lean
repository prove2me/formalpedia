-- Prove2me | Theorems.hex_81.hex_af.Thm_PositivityTheory_ThKF0_Grow_schr_add
-- name    : PositivityTheory.ThKF0.Grow.schr_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:42:30.541652+00:00
-- url     : https://prove2.me/theorems/81aff059-e59b-5aea-b4d6-ee4c68c98f58
-- title:
--   Grow: schr add
-- statement:
--   The Grow construction uses the schr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L173-L174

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

theorem PositivityTheory.ThKF0.Grow.schr_add (ψ : AddChar (AF F) ℂ) (w : Pt F κ) (Φ Ψ : (κ → AF F) → ℂ) :
    schr ψ w (Φ + Ψ) = schr ψ w Φ + schr ψ w Ψ := by sorry
