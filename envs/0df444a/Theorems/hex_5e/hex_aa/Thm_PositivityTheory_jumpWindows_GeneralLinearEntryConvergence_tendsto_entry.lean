-- Prove2me | Theorems.hex_5e.hex_aa.Thm_PositivityTheory_jumpWindows_GeneralLinearEntryConvergence_tendsto_entry
-- name    : PositivityTheory.jumpWindows.GeneralLinearEntryConvergence.tendsto_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:04:31.607379+00:00
-- url     : https://prove2.me/theorems/5eaa0136-b3e1-58ed-b705-400ba0362d2b
-- title:
--   General Linear Entry Convergence: tendsto entry
-- statement:
--   The General Linear Entry Convergence construction uses the tendsto entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GeneralLinearEntryConvergence.lean#L71-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GeneralLinearEntryConvergence.lean#L71-L101

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_85.hex_10.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GeneralLinearEntryConvergence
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
open PositivityTheory.jumpWindows.GeneralLinearEntryConvergence
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem PositivityTheory.jumpWindows.GeneralLinearEntryConvergence.tendsto_entry (S : Finset (Pl E)) (x : GA E a) (z : Finset (Pl E) → GA E a)
    (hinf : ∀ T, cInf (z T) = cInf x) (hloc : ∀ T w, (w ∈ S ∨ w ∈ T) → cLoc w (z T) = cLoc w x)
    (hone : ∀ T w, w ∉ S → w ∉ T → cLoc w (z T) = 1) (i j : Fin a) :
    Tendsto (fun T => (z T).val i j) atTop (𝓝 (x.val i j)) := by sorry
