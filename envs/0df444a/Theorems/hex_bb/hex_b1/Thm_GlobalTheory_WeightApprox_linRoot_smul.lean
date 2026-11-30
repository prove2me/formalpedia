-- Prove2me | Theorems.hex_bb.hex_b1.Thm_GlobalTheory_WeightApprox_linRoot_smul
-- name    : GlobalTheory.WeightApprox.linRoot_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:38.941187+00:00
-- url     : https://prove2.me/theorems/bbb1c7e5-8b0f-4787-94ae-83fe4371e911
-- title:
--   Weight Approx: lin Root smul
-- statement:
--   The Weight Approx construction uses the lin Root smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoIntegralWeightsApproxReal.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoIntegralWeightsApproxReal.lean#L7-L13

import Mathlib
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_c6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula Filter Topology
open GlobalTheory GlobalTheory.WeightApprox

theorem GlobalTheory.WeightApprox.linRoot_smul {ι : Type} [Fintype ι] {N : ℕ} (t : ℝ) (w : ι → Fin N → ℝ) :
    linRoot (fun τ i => t * w τ i) = C t * linRoot w := by sorry
