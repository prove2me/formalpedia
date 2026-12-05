-- Prove2me | Theorems.hex_49.hex_14.Thm_GlobalTheory_ShellU_measure_eq_relIndex_mul
-- name    : GlobalTheory.ShellU.measure_eq_relIndex_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:53:34.450649+00:00
-- url     : https://prove2.me/theorems/49141f99-c401-588c-ba98-f1da5d4d3135
-- title:
--   Shell U: measure eq rel Index mul
-- statement:
--   The Shell U construction uses the measure eq rel Index mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylCellStabilizerMeasure.lean#L176-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylCellStabilizerMeasure.lean#L176-L195

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_2b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylCellUnitaryGroupLongSimpleReflectionIff
import Definitions.hex_2b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylCellStabilizerMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.ShellU

theorem GlobalTheory.ShellU.measure_eq_relIndex_mul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (H K : Subgroup G) (hH : MeasurableSet (H : Set G)) (hK : MeasurableSet (K : Set G)) (hle : H ≤ K)
    (hi : H.relIndex K ≠ 0) : μ K = (H.relIndex K : ENNReal) * μ H := by sorry
