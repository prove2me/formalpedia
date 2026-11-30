-- Prove2me | Theorems.hex_b3.hex_6f.Thm_GlobalTheory_TubeDeriv_Jet_clm
-- name    : GlobalTheory.TubeDeriv.Jet.clm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:10:10.48824+00:00
-- url     : https://prove2.me/theorems/b36f5a7b-1503-5975-86e6-7e1191043271
-- title:
--   Jet: clm
-- statement:
--   The Jet construction uses the clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L27-L27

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.TubeDeriv.Jet.clm (L : E →L[ℝ] ℂ) : Jet (fun x => L x) 0 (fun x => L x) := by sorry
