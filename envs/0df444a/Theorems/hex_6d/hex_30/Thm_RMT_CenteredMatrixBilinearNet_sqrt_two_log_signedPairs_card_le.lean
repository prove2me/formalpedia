-- Prove2me | Theorems.hex_6d.hex_30.Thm_RMT_CenteredMatrixBilinearNet_sqrt_two_log_signedPairs_card_le
-- name    : RMT.CenteredMatrixBilinearNet.sqrt_two_log_signedPairs_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:09.776998+00:00
-- url     : https://prove2.me/theorems/6d301709-432b-5e49-a879-f892904ec6ea
-- title:
--   Centered Matrix Bilinear Net: sqrt two log signed Pairs card le
-- statement:
--   The Centered Matrix Bilinear Net construction uses the sqrt two log signed Pairs card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1237-L1297
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1237-L1297

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.CenteredMatrixBilinearNet.sqrt_two_log_signedPairs_card_le {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN_domain :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))))
    (hN_codomain :
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m)))) :
    √(2 * log (N.signedPairs.card : ℝ)) ≤ 7 * (√(m : ℝ) + √(n : ℝ)) := by sorry
