-- Prove2me | Theorems.hex_7f.hex_af.Thm_GlobalTheory_InterpCurv_del_log_sq_le_and_levi_log_le
-- name    : GlobalTheory.InterpCurv.del_log_sq_le_and_levi_log_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:35.51407+00:00
-- url     : https://prove2.me/theorems/7fafc8fe-07b1-444a-abe8-db49e9d2cceb
-- title:
--   Interp Curv: del log sq le and levi log le
-- statement:
--   The Interp Curv construction uses the del log sq le and levi log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogRadiusDelNormBound.lean#L10-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogRadiusDelNormBound.lean#L10-L46

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_8c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.InterpCurv

theorem GlobalTheory.InterpCurv.del_log_sq_le_and_levi_log_le (ι : Type) [Fintype ι] (r : (ι → ℂ) → ℝ) (G : Matrix ι ι ℂ)
    (CP : ℝ) (z : ι → ℂ) (hr : ContDiffAt ℝ 2 r z) (h0 : 0 < r z) (hG : G.PosSemidef)
    (h1 : FormLe (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2)) (fun ξ η => CP * formOf G ξ η))
    (h2 : FormAbsLe (ddc (fun x => Real.log (r x)) z) CP (formOf G)) (ξ : ι → ℂ) :
    ‖del (fun x => ((Real.log (r x) : ℝ) : ℂ)) z ξ‖ ^ 2 ≤ 2 * Real.pi * |CP| * gnorm G ξ ^ 2 ∧
      |(leviForm (fun x => Real.log (r x)) z ξ ξ).re| ≤ 2 * Real.pi * |CP| * gnorm G ξ ^ 2 := by sorry
