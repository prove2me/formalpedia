-- Prove2me | Theorems.hex_91.hex_7d.Thm_GlobalTheory_DiscSpec_ByClassModel_isSpehOf_of_isQuotOf
-- name    : GlobalTheory.DiscSpec.ByClassModel.isSpehOf_of_isQuotOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:12.056536+00:00
-- url     : https://prove2.me/theorems/917da4f8-ef67-5253-b1c3-76ff3a6106dc
-- title:
--   By Class Model: is Speh Of of is Quot Of
-- statement:
--   The By Class Model construction uses the is Speh Of of is Quot Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/IsSpehOfOfIsQuotOf.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/IsSpehOfOfIsQuotOf.lean#L120-L125

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_75.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DegreesPos_87e90d87123b4ca3
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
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
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.ByClassModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem GlobalTheory.DiscSpec.ByClassModel.isSpehOf_of_isQuotOf {V V' : Submodule ℂ (Sm E N)} (hq : IsQuotOf V' V) {a d : ℕ} {π : CuspSub E a}
    (h : IsSpehOf V π d) : IsSpehOf V' π d := by sorry
