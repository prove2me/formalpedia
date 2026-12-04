-- Prove2me | Theorems.hex_89.hex_6d.Thm_GlobalTheory_RawThetaSup_norm_rawThetaSeries_index_bound_le_sqrt
-- name    : GlobalTheory.RawThetaSup.norm_rawThetaSeries_index_bound_le_sqrt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:08:44.942513+00:00
-- url     : https://prove2.me/theorems/896de736-0d79-54f2-b164-ff38b200410b
-- title:
--   Raw Theta Sup: norm raw Theta Series index bound le sqrt
-- statement:
--   The Raw Theta Sup construction uses the norm raw Theta Series index bound le sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRawThetaSeriesIndexBoundLeSqrt.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRawThetaSeriesIndexBoundLeSqrt.lean#L18-L31

import Mathlib
import Definitions.hex_d1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormShortGeneratorEvalLeOrthonormalFrame
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_f0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRawThetaSeriesIndexBoundLeSqrt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.RawThetaSup
open GlobalTheory.Dict.ShortPoint

theorem GlobalTheory.RawThetaSup.norm_rawThetaSeries_index_bound_le_sqrt {κ t : ℂ} {m z Q : ℕ} {J B : ℝ} {j : ℕ} (hJ : J = j) (hj : 0 < j) (hz : z = m * j)
    (hC : 0 ≤ 1 * (B / Real.sqrt J)) (h : ‖((Q : ℂ))⁻¹ * (κ * t)‖ ≤ 1 * (B / Real.sqrt J)) :
    ‖(1 : ℂ)⁻¹ * (m : ℂ)⁻¹ * (Q : ℂ)⁻¹ * (z : ℂ) * κ * t‖ ≤ Real.sqrt J * B := by sorry
