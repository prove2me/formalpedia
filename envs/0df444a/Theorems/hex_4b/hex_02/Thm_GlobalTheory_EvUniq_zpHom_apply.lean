-- Prove2me | Theorems.hex_4b.hex_02.Thm_GlobalTheory_EvUniq_zpHom_apply
-- name    : GlobalTheory.EvUniq.zpHom_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:43:10.608046+00:00
-- url     : https://prove2.me/theorems/4b0288d8-07aa-475b-98f8-5240e4dcf153
-- title:
--   Ev Uniq: zp Hom apply
-- statement:
--   The Ev Uniq construction uses the zp Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalSeriesAndDerivUniqueOfCoefficients.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalSeriesAndDerivUniqueOfCoefficients.lean#L18-L19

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

theorem GlobalTheory.EvUniq.zpHom_apply (z : ℤ_[p]) : zpHom Ω z = zp Ω z := by sorry
