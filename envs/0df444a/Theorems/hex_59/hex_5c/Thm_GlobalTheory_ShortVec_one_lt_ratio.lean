-- Prove2me | Theorems.hex_59.hex_5c.Thm_GlobalTheory_ShortVec_one_lt_ratio
-- name    : GlobalTheory.ShortVec.one_lt_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:57:14.158993+00:00
-- url     : https://prove2.me/theorems/595cff5c-7c63-5c9e-97f6-c57bf045f338
-- title:
--   Short Vec: one lt ratio
-- statement:
--   The Short Vec construction uses the one lt ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShortVectorUnimodularHermitianLatticeRankT.lean#L215-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShortVectorUnimodularHermitianLatticeRankT.lean#L215-L235

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_47.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiDegC
import Definitions.hex_ab.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.ShortVec

theorem GlobalTheory.ShortVec.one_lt_ratio {f : ℕ} (hf : 0 < f) {D P n : ℝ} (hD : 0 < D) (hP : 0 < P) (hPn : P ≤ n) :
    1 < (Real.pi ^ 2 / 2) ^ f * D / P /
      (2 ^ (4 * f) * (((2 : ℝ)⁻¹ ^ f * Real.sqrt D) ^ 2 / n)) := by sorry
