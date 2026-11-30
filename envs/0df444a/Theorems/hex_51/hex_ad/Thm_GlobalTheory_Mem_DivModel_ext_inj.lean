-- Prove2me | Theorems.hex_51.hex_ad.Thm_GlobalTheory_Mem_DivModel_ext_inj
-- name    : GlobalTheory.Mem.DivModel.ext_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:57:30.779062+00:00
-- url     : https://prove2.me/theorems/51ad4ffc-cca4-5799-a402-a7c3c90df3b7
-- title:
--   Div Model: ext inj
-- statement:
--   The Div Model construction uses the ext inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L30-L33

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] {V M ι : Type} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.Mem.DivModel.ext_inj (σ : K →+* ℂ) (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V)
    (h : LinearIndependent ℂ (fun a => e (b a))) : Function.Injective (ext σ e b) := by sorry
