-- Prove2me | Theorems.hex_be.hex_53.Thm_GlobalTheory_ChernReg_contDiff_cutoff
-- name    : GlobalTheory.ChernReg.contDiff_cutoff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:26:10.02496+00:00
-- url     : https://prove2.me/theorems/be5397f3-71d1-57b2-9d57-3edaa6958dfd
-- title:
--   Chern Reg: cont Diff cutoff
-- statement:
--   The Chern Reg construction uses the cont Diff cutoff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffCutoff.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffCutoff.lean#L10-L23

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_75.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffCutoff
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernReg
open Polynomial

theorem GlobalTheory.ChernReg.contDiff_cutoff : ContDiff ℝ ∞ GlobalTheory.ChernReg.cutoff := by sorry
