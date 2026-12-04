-- Prove2me | Theorems.hex_a5.hex_2a.Thm_GlobalTheory_DiscSpec_ResidualModel_isDiscrete_of_isNormalised
-- name    : GlobalTheory.DiscSpec.ResidualModel.isDiscrete_of_isNormalised
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:04.249662+00:00
-- url     : https://prove2.me/theorems/a52a0fa8-f93a-5134-83d6-02fbb0f8a85e
-- title:
--   Residual Model: is Discrete of is Normalised
-- statement:
--   The Residual Model construction uses the is Discrete of is Normalised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/DegreesPos.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/DegreesPos.lean#L56-L59

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Definitions.hex_75.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DegreesPos_87e90d87123b4ca3
import Theorems.hex_28.hex_bb.Thm_GlobalTheory_DiscSpec_Model_isDiscrete_of_isNormalised
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.ResidualModel

theorem GlobalTheory.DiscSpec.ResidualModel.isDiscrete_of_isNormalised (H : GlobalTheory.Published.DiscreteSpectrumResidual) {E : Type} [Field E] [NumberField E]
    [IsTotallyComplex E] {a : ℕ} (ha : 1 ≤ a) (π : CuspSub E a) (hn : IsNormalised π) :
    ∃ V : Submodule ℂ (Sm E a), IsDiscrete V ∧ IsSpehOf V π 1 := by sorry
