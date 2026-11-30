-- Prove2me | Theorems.hex_a7.hex_22.Thm_GlobalTheory_ZetaPartialSum_norm_tailInt_le
-- name    : GlobalTheory.ZetaPartialSum.norm_tailInt_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:12:10.834117+00:00
-- url     : https://prove2.me/theorems/a7221b5f-10e4-4295-baed-a5eaab478525
-- title:
--   Zeta Partial Sum: norm tail Int le
-- statement:
--   The Zeta Partial Sum construction uses the norm tail Int le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormRiemannZetaSubPartialSumLe.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormRiemannZetaSubPartialSumLe.lean#L12-L25

import Mathlib
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import Definitions.hex_ce.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open Set
open GlobalTheory GlobalTheory.ZetaPartialSum
open GlobalTheory.ZetaHalfPlane

theorem GlobalTheory.ZetaPartialSum.norm_tailInt_le {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖tailInt s a‖ ≤ a ^ (-s.re) / s.re := by sorry
