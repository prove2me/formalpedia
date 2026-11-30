-- Prove2me | Theorems.hex_a6.hex_e7.Thm_GlobalTheory_ExpSumUniq_chr_eq_prod
-- name    : GlobalTheory.ExpSumUniq.chr_eq_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:00.286024+00:00
-- url     : https://prove2.me/theorems/a6e7b733-eea5-4ee8-a054-091a9c3a505d
-- title:
--   Exp Sum Uniq: chr eq prod
-- statement:
--   The Exp Sum Uniq construction uses the chr eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishing.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishing.lean#L27-L30

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq

theorem GlobalTheory.ExpSumUniq.chr_eq_prod {N : ℕ} (μ t : Fin N → ℝ) :
    chr μ t = ∏ j, Complex.exp (2 * Real.pi * Complex.I * ((μ j : ℂ) * (t j : ℂ))) := by sorry
