-- Prove2me | Theorems.hex_70.hex_e3.Thm_GlobalTheory_LocalFieldIso_resCard_padic
-- name    : GlobalTheory.LocalFieldIso.resCard_padic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:38:37.642111+00:00
-- url     : https://prove2.me/theorems/70e34aa4-490e-58c3-aa4e-0e47ba1feaf2
-- title:
--   Local Field Iso: res Card padic
-- statement:
--   The Local Field Iso construction uses the res Card padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicRingEquivAdicCompletionPlaceUnramifiedDegre.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicRingEquivAdicCompletionPlaceUnramifiedDegre.lean#L14-L28

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_80.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RestrictMem_e72bf1a192a29d5e
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_87.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRingEquivLocalFieldPreservesValuation
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_db.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicRingEquivAdicCompletionPlaceUnramifiedDegre
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocalFieldIso

theorem GlobalTheory.LocalFieldIso.resCard_padic (g : ℕ) [Fact g.Prime] : GlobalTheory.SplitWeil.resCard ℚ_[g] = g := by sorry
