-- Prove2me | Theorems.hex_a4.hex_37.Thm_GlobalTheory_WittBound_sum_mul_star_eq_zero
-- name    : GlobalTheory.WittBound.sum_mul_star_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:22:33.729843+00:00
-- url     : https://prove2.me/theorems/a437ffe8-a6d9-58e5-a9d8-29e9ab58834d
-- title:
--   Witt Bound: sum mul star eq zero
-- statement:
--   The Witt Bound construction uses the sum mul star eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L19-L26

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittBound
open Matrix

theorem GlobalTheory.WittBound.sum_mul_star_eq_zero {p : Type} [Fintype p] (y : p → ℂ) (h : ∑ i, y i * star (y i) = 0) : y = 0 := by sorry
