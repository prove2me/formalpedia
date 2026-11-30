-- Prove2me | Theorems.hex_66.hex_c5.Thm_GlobalTheory_OrbDesc_NSum_measurableSet_of_open_compact
-- name    : GlobalTheory.OrbDesc.NSum.measurableSet_of_open_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:07.118961+00:00
-- url     : https://prove2.me/theorems/66c558b3-7461-5f35-a643-a35f9cb4c73d
-- title:
--   NSum: measurable Set of open compact
-- statement:
--   The NSum construction uses the measurable Set of open compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L131-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L131-L158

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum
variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [MeasurableSpace K]
  [BorelSpace K] {a b : ℕ}

theorem GlobalTheory.OrbDesc.NSum.measurableSet_of_open_compact (M : AddSubgroup (Fin a → Fin b → K))
    (ho : IsOpen (M : Set (Fin a → Fin b → K))) (hc : IsCompact (M : Set (Fin a → Fin b → K))) :
    MeasurableSet (M : Set (Fin a → Fin b → K)) := by sorry
