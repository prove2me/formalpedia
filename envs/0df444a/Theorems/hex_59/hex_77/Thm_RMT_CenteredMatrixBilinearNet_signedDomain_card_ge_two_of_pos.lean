-- Prove2me | Theorems.hex_59.hex_77.Thm_RMT_CenteredMatrixBilinearNet_signedDomain_card_ge_two_of_pos
-- name    : RMT.CenteredMatrixBilinearNet.signedDomain_card_ge_two_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:22.04988+00:00
-- url     : https://prove2.me/theorems/59776376-d152-515e-9ba2-9523e186c448
-- title:
--   Centered Matrix Bilinear Net: signed Domain card ge two of pos
-- statement:
--   The Centered Matrix Bilinear Net construction uses the signed Domain card ge two of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1167-L1174
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1167-L1174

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

theorem RMT.CenteredMatrixBilinearNet.signedDomain_card_ge_two_of_pos {m n : ℕ} {ε : ℝ}
    (N : CenteredMatrixBilinearNet m n ε) (hn : 0 < n) :
    2 ≤ N.signedDomain.card := by sorry
