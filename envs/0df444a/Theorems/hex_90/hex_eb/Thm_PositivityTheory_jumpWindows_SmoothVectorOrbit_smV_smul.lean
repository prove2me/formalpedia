-- Prove2me | Theorems.hex_90.hex_eb.Thm_PositivityTheory_jumpWindows_SmoothVectorOrbit_smV_smul
-- name    : PositivityTheory.jumpWindows.SmoothVectorOrbit.smV_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:22:37.006608+00:00
-- url     : https://prove2.me/theorems/90eb9412-c7e3-5799-9615-155349a3903b
-- title:
--   Smooth Vector Orbit: sm V smul
-- statement:
--   The Smooth Vector Orbit construction uses the sm V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorOrbit.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorOrbit.lean#L19-L23

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_f9.hex_01.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SmoothVectorOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.SmoothVectorOrbit

theorem PositivityTheory.jumpWindows.SmoothVectorOrbit.smV_smul {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) (c : ℂ) (v : X) (h : SmV ρ v) : SmV ρ (c • v) := by sorry
