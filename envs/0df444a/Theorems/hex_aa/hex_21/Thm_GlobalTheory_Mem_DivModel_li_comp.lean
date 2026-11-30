-- Prove2me | Theorems.hex_aa.hex_21.Thm_GlobalTheory_Mem_DivModel_li_comp
-- name    : GlobalTheory.Mem.DivModel.li_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:57:39.695255+00:00
-- url     : https://prove2.me/theorems/aa215dd2-e045-5f0a-86f6-3d06633e41d3
-- title:
--   Div Model: li comp
-- statement:
--   The Div Model construction uses the li comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L35-L45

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

theorem GlobalTheory.Mem.DivModel.li_comp [Fintype ι] {V' ι' : Type} [AddCommGroup V'] [Module K V'] (σ : K →+* ℂ) (e : V →ₛₗ[σ] M)
    (b : Module.Basis ι K V) (h : LinearIndependent ℂ (fun a => e (b a))) (ψ : V' →ₗ[K] V)
    (hψ : Function.Injective ψ) (b' : Module.Basis ι' K V') :
    LinearIndependent ℂ (fun a => e (ψ (b' a))) := by sorry
