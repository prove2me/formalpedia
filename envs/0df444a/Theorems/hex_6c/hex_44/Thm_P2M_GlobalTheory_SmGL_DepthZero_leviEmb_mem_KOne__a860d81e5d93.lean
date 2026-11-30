-- Prove2me | Theorems.hex_6c.hex_44.Thm_P2M_GlobalTheory_SmGL_DepthZero_leviEmb_mem_KOne__a860d81e5d93
-- name    : P2M_GlobalTheory_SmGL_DepthZero_leviEmb_mem_KOne__a860d81e5d93
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:57.008251+00:00
-- url     : https://prove2.me/theorems/6c445c9c-7f73-5728-bd9c-710a29b47caa
-- title:
--   P2 M Global Theory Sm GL Depth Zero levi Emb mem KOne  a860d81e5d93: P2 M Global Theory Sm GL Depth Zero levi Emb mem KOne  a860d81e5d93
-- statement:
--   The P2 M Global Theory Sm GL Depth Zero levi Emb mem KOne  a860d81e5d93 construction uses the P2 M Global Theory Sm GL Depth Zero levi Emb mem KOne  a860d81e5d93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContractNeZero.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContractNeZero.lean#L70-L80

import Mathlib
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContractMultilinearApply
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.DepthZero
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.StepData ValuativeRel
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
variable {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]

theorem P2M_GlobalTheory_SmGL_DepthZero_leviEmb_mem_KOne__a860d81e5d93 (e : (Σ a, m a) ≃ n) {g : Levi k m} (hg : ∀ a, g a ∈ KOne k (m a)) :
    leviEmb k e g ∈ KOne k n := by sorry

alias «GlobalTheory».«SmGL».«DepthZero».«leviEmb_mem_KOne₁» := P2M_GlobalTheory_SmGL_DepthZero_leviEmb_mem_KOne__a860d81e5d93
