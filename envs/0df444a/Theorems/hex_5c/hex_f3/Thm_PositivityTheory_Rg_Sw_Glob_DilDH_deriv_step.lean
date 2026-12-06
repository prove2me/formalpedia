-- Prove2me | Theorems.hex_5c.hex_f3.Thm_PositivityTheory_Rg_Sw_Glob_DilDH_deriv_step
-- name    : PositivityTheory.Rg.Sw.Glob.DilDH.deriv_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:59:19.645617+00:00
-- url     : https://prove2.me/theorems/5cf380a4-8950-5cc9-ac70-a5a17e463bbf
-- title:
--   Dil DH: deriv step
-- statement:
--   The Dil DH construction uses the deriv step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DerivStep.lean#L13-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DerivStep.lean#L13-L82

import Definitions.hex_57.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DilDSt
import Definitions.hex_8d.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerivStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology Metric
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DilDH
variable {E : Type} [MetricSpace E] [ProperSpace E]

theorem PositivityTheory.Rg.Sw.Glob.DilDH.deriv_step {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E → ℂ}
    (hc : ContinuousOn (fun p : ℂ × E => g p.1 p.2) (U ×ˢ Set.univ))
    (hd : ∀ u, DifferentiableOn ℂ (fun z => g z u) U) :
    ContinuousOn (fun p : ℂ × E => deriv (fun z => g z p.2) p.1) (U ×ˢ Set.univ) := by sorry
