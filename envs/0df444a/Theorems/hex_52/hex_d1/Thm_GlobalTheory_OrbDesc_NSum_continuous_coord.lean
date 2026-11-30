-- Prove2me | Theorems.hex_52.hex_d1.Thm_GlobalTheory_OrbDesc_NSum_continuous_coord
-- name    : GlobalTheory.OrbDesc.NSum.continuous_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:07.285897+00:00
-- url     : https://prove2.me/theorems/52d1d2d0-796f-54a2-8600-3500e01edd47
-- title:
--   NSum: continuous coord
-- statement:
--   The NSum construction uses the continuous coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L64-L65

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
variable [TopologicalSpace K] [IsTopologicalRing K]

theorem GlobalTheory.OrbDesc.NSum.continuous_coord (e : ι ≃ Fin a ⊕ Fin b) : Continuous (coord e : GL ι K → Fin a → Fin b → K) := by sorry
