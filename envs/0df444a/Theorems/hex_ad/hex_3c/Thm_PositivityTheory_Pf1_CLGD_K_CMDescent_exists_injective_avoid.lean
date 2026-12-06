-- Prove2me | Theorems.hex_ad.hex_3c.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_exists_injective_avoid
-- name    : PositivityTheory.Pf1.CLGD.K.CMDescent.exists_injective_avoid
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:16:47.590437+00:00
-- url     : https://prove2.me/theorems/ad3c7660-b5d0-5bd8-8101-1ba652251583
-- title:
--   CMDescent: exists injective avoid
-- statement:
--   The CMDescent construction uses the exists injective avoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L353-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L353-L359

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent

theorem PositivityTheory.Pf1.CLGD.K.CMDescent.exists_injective_avoid {α ι : Type*} [Finite ι] (P : ι → α → Prop)
    (h : ∀ i (S : Set α), S.Finite → ∃ a ∉ S, P i a) (S₀ : Set α) (hS₀ : S₀.Finite) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∉ S₀ ∧ P i (f i) := by sorry
