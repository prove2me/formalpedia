-- Prove2me | Theorems.hex_67.hex_3b.Thm_GlobalTheory_Mem_DivModel_ext_one_tmul
-- name    : GlobalTheory.Mem.DivModel.ext_one_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:57:30.763056+00:00
-- url     : https://prove2.me/theorems/673beffd-69fe-5ad4-a463-7474796c4261
-- title:
--   Div Model: ext one tmul
-- statement:
--   The Div Model construction uses the ext one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L19-L28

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

theorem GlobalTheory.Mem.DivModel.ext_one_tmul [Fintype ι] (σ : K →+* ℂ) (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V) (x : V) :
    letI := σ.toAlgebra; ext σ e b ((1 : ℂ) ⊗ₜ[K] x) = e x := by sorry
