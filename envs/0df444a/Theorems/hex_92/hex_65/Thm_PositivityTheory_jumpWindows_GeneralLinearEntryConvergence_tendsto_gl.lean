-- Prove2me | Theorems.hex_92.hex_65.Thm_PositivityTheory_jumpWindows_GeneralLinearEntryConvergence_tendsto_gl
-- name    : PositivityTheory.jumpWindows.GeneralLinearEntryConvergence.tendsto_gl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:04:34.878309+00:00
-- url     : https://prove2.me/theorems/926527a3-6244-5d14-85f5-695e59a4c0b2
-- title:
--   General Linear Entry Convergence: tendsto gl
-- statement:
--   The General Linear Entry Convergence construction uses the tendsto gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GeneralLinearEntryConvergence.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GeneralLinearEntryConvergence.lean#L60-L67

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

theorem PositivityTheory.jumpWindows.GeneralLinearEntryConvergence.tendsto_gl {ι : Type} {l : Filter ι} (x : GA E a) (z : ι → GA E a)
    (h1 : ∀ i j, Tendsto (fun t => (z t).val i j) l (𝓝 (x.val i j)))
    (h2 : ∀ i j, Tendsto (fun t => (z t)⁻¹.val i j) l (𝓝 (x⁻¹.val i j))) : Tendsto z l (𝓝 x) := by sorry
