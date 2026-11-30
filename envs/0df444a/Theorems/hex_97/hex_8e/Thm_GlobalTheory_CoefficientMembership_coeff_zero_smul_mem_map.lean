-- Prove2me | Theorems.hex_97.hex_8e.Thm_GlobalTheory_CoefficientMembership_coeff_zero_smul_mem_map
-- name    : GlobalTheory.CoefficientMembership.coeff_zero_smul_mem_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:58:00.164947+00:00
-- url     : https://prove2.me/theorems/978e1ff3-bf5c-55bd-ae54-3e6f4dd3240d
-- title:
--   Coefficient Membership: coeff zero smul mem map
-- statement:
--   The Coefficient Membership construction uses the coeff zero smul mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroSmulMemMap.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroSmulMemMap.lean#L24-L39

import Mathlib
import Definitions.hex_2a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoefficientMembership

theorem GlobalTheory.CoefficientMembership.coeff_zero_smul_mem_map : ∀ {O V : Type} [inst : CommRing O] [inst_1 : AddCommGroup V] [inst_2 : Module O V] (T : Module.End O V) (Rp : Polynomial O), (Polynomial.aeval T : Polynomial O → Module.End O V) Rp * T = (0 : Module.End O V) → ∀ (Z : Submodule O V), (∀ z ∈ Z, (T : V → V) z ∈ Z) → ∀ w ∈ Z, w ∈ LinearMap.range T → Polynomial.coeff Rp (0 : ℕ) • w ∈ Submodule.map T Z := by sorry
