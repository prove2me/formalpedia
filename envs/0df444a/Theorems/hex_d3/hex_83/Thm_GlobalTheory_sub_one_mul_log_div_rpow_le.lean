-- Prove2me | Theorems.hex_d3.hex_83.Thm_GlobalTheory_sub_one_mul_log_div_rpow_le
-- name    : GlobalTheory.sub_one_mul_log_div_rpow_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:52:01.509802+00:00
-- url     : https://prove2.me/theorems/d3835dd2-2a59-518f-bd5c-53649ddf08a6
-- title:
--   Global Theory: sub one mul log div rpow le
-- statement:
--   The Global Theory construction uses the sub one mul log div rpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotSummableInvPrimesCongrNegOne.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotSummableInvPrimesCongrNegOne.lean#L11-L25

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_51.hex_0c.Def_Formalism_DirichletDensity_DirichletDensityProofs_APLogDensity
import Definitions.hex_ee.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotSummableInvPrimesCongrNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory

theorem GlobalTheory.sub_one_mul_log_div_rpow_le (n : ℕ) (hn : 1 < n) {x : ℝ} (hx : 1 < x) :
    (x - 1) * (Real.log n / (n : ℝ) ^ x) ≤ 1 / n := by sorry
