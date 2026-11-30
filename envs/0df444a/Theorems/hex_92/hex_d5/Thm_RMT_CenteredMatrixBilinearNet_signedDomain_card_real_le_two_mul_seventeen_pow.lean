-- Prove2me | Theorems.hex_92.hex_d5.Thm_RMT_CenteredMatrixBilinearNet_signedDomain_card_real_le_two_mul_seventeen_pow
-- name    : RMT.CenteredMatrixBilinearNet.signedDomain_card_real_le_two_mul_seventeen_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:00.297255+00:00
-- url     : https://prove2.me/theorems/92d5640d-2b4d-50b0-9bae-b033fdf3fb29
-- title:
--   Centered Matrix Bilinear Net: signed Domain card real le two mul seventeen pow
-- statement:
--   The Centered Matrix Bilinear Net construction uses the signed Domain card real le two mul seventeen pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1177-L1189
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1177-L1189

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

theorem RMT.CenteredMatrixBilinearNet.signedDomain_card_real_le_two_mul_seventeen_pow {m n : ℕ}
    (hn : 0 < n) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN_domain :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n)))) :
    (N.signedDomain.card : ℝ) ≤ 2 * 17 ^ n := by sorry
