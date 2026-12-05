-- Prove2me | Theorems.hex_75.hex_d1.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_sgn_eq_one_iff
-- name    : PositivityTheory.Pf1.CLGD.K.CMDescent.sgn_eq_one_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:17:51.636746+00:00
-- url     : https://prove2.me/theorems/75d1b711-fbf5-5699-9dc4-a5ef64794e55
-- title:
--   CMDescent: sgn eq one iff
-- statement:
--   The CMDescent construction uses the sgn eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L388-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L388-L396

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_d8.hex_6b.Thm_Formalism_TwoAdicCyclotomicDecomposition_sgn_eq_one_iff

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
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Pf1.CLGD.K.CMDescent.sgn_eq_one_iff (g : E ≃ₐ[maximalRealSubfield E] E) : sgn E g = 1 ↔ g = 1 := by sorry
