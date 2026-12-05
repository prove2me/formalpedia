-- Prove2me | Theorems.hex_ac.hex_ee.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_exists_finiteDimensional_fixingSubgroup_le
-- name    : PositivityTheory.Pf1.CLGD.K.CMDescent.exists_finiteDimensional_fixingSubgroup_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:15:54.456242+00:00
-- url     : https://prove2.me/theorems/acee2604-4fdc-595e-a0c0-5050d8c86ba4
-- title:
--   CMDescent: exists finite Dimensional fixing Subgroup le
-- statement:
--   The CMDescent construction uses the exists finite Dimensional fixing Subgroup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L26-L31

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
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]

theorem PositivityTheory.Pf1.CLGD.K.CMDescent.exists_finiteDimensional_fixingSubgroup_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    (N : Subgroup (L ≃ₐ[K] L)) (hN : IsOpen (N : Set (L ≃ₐ[K] L))) :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧ M.fixingSubgroup ≤ N := by sorry
