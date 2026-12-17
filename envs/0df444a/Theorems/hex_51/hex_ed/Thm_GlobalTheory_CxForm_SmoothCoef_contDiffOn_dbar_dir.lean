-- Prove2me | Theorems.hex_51.hex_ed.Thm_GlobalTheory_CxForm_SmoothCoef_contDiffOn_dbar_dir
-- name    : GlobalTheory.CxForm.SmoothCoef.contDiffOn_dbar_dir
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:57.689925+00:00
-- url     : https://prove2.me/theorems/51edf3d0-788a-5ddc-8cbd-02c6f16d34f9
-- title:
--   Smooth Coef: cont Diff On dbar dir
-- statement:
--   The Smooth Coef construction uses the cont Diff On dbar dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnCoefficientsDelOperatorDbarOperator.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnCoefficientsDelOperatorDbarOperator.lean#L17-L21

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsDelOperatorDbarOperator
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.SmoothCoef

theorem GlobalTheory.CxForm.SmoothCoef.contDiffOn_dbar_dir {n : ℕ} {s : Set (V n)} {f : V n → ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (e : V n) :
    ContDiffOn ℝ ∞ (fun v => dbar f v e) s := by sorry
