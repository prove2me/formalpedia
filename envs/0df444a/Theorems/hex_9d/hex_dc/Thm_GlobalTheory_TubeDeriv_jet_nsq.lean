-- Prove2me | Theorems.hex_9d.hex_dc.Thm_GlobalTheory_TubeDeriv_jet_nsq
-- name    : GlobalTheory.TubeDeriv.jet_nsq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:39:54.601839+00:00
-- url     : https://prove2.me/theorems/9ddc9252-d63d-5003-b812-173bbe099b77
-- title:
--   Tube Deriv: jet nsq
-- statement:
--   The Tube Deriv construction uses the jet nsq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L114-L119

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.TubeDeriv
variable {k : ℕ}

theorem GlobalTheory.TubeDeriv.jet_nsq : Jet (fun x : Par k => (nsq (hv x.2.2) : ℂ)) 0 (fun _ => 0) := by sorry
