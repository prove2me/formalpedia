-- Prove2me | Theorems.hex_b7.hex_73.Thm_GlobalTheory_UpInj_LocalSum_mem_dc_self
-- name    : GlobalTheory.UpInj.LocalSum.mem_dc_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:54.148477+00:00
-- url     : https://prove2.me/theorems/b773dc74-edb9-594b-8c76-8bd0b2c0550a
-- title:
--   Local Sum: mem dc self
-- statement:
--   The Local Sum construction uses the mem dc self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumLocalEulerFactorHeckeOperators.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumLocalEulerFactorHeckeOperators.lean#L12-L13

import Mathlib
import Definitions.hex_f8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivAtOfCfEqOne
import Definitions.hex_f9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumLocalEulerFactorHeckeOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UpInj GlobalTheory.UpInj.LocalSum

theorem GlobalTheory.UpInj.LocalSum.mem_dc_self {Γ : Type} [Group Γ] (K : Subgroup Γ) (c : Γ →* Γ) (g : Γ) : g ∈ dc K c g := by sorry
