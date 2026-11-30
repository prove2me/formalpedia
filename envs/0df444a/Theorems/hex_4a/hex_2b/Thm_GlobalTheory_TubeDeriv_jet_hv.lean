-- Prove2me | Theorems.hex_4a.hex_2b.Thm_GlobalTheory_TubeDeriv_jet_hv
-- name    : GlobalTheory.TubeDeriv.jet_hv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:39:53.861465+00:00
-- url     : https://prove2.me/theorems/4a2b8455-0605-538f-a63d-07d3652db8fa
-- title:
--   Tube Deriv: jet hv
-- statement:
--   The Tube Deriv construction uses the jet hv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L98-L103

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

theorem GlobalTheory.TubeDeriv.jet_hv (j : Fin k) : Jet (fun x : Par k => hv x.2.2 j) 0 (fun x => hv x.2.2 j) := by sorry
