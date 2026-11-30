-- Prove2me | Theorems.hex_4d.hex_cc.Thm_GlobalTheory_EvUniq_zp_neg
-- name    : GlobalTheory.EvUniq.zp_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:45:55.266314+00:00
-- url     : https://prove2.me/theorems/4dcc3f1f-2dec-5ec2-a0e7-13bfb96deac4
-- title:
--   Ev Uniq: zp neg
-- statement:
--   The Ev Uniq construction uses the zp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalSeriesAndDerivUniqueOfCoefficients.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalSeriesAndDerivUniqueOfCoefficients.lean#L21-L22

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.EvUniq
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.EvUniq.zp_neg (z : ℤ_[p]) : zp Ω (-z) = - zp Ω z := by sorry
