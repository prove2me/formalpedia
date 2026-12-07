-- Prove2me | Theorems.hex_60.hex_9c.Thm_GlobalTheory_UpInj_LocalSum_mul_mem_dc
-- name    : GlobalTheory.UpInj.LocalSum.mul_mem_dc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:53.492903+00:00
-- url     : https://prove2.me/theorems/609c75ab-b30d-54e3-b325-02db59eecc07
-- title:
--   Local Sum: mul mem dc
-- statement:
--   The Local Sum construction uses the mul mem dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumLocalEulerFactorHeckeOperators.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumLocalEulerFactorHeckeOperators.lean#L15-L18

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

theorem GlobalTheory.UpInj.LocalSum.mul_mem_dc {Γ : Type} [Group Γ] (K : Subgroup Γ) (c : Γ →* Γ) {g y k : Γ} (h : y ∈ dc K c g)
    (hk : k ∈ K) (hck : c k = k) : y * k ∈ dc K c g := by sorry
