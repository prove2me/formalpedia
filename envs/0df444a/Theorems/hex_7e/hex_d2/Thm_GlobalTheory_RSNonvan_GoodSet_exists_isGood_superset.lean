-- Prove2me | Theorems.hex_7e.hex_d2.Thm_GlobalTheory_RSNonvan_GoodSet_exists_isGood_superset
-- name    : GlobalTheory.RSNonvan.GoodSet.exists_isGood_superset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:00.758546+00:00
-- url     : https://prove2.me/theorems/7ed2e1f8-47b2-5d4f-a715-66fc8e944f77
-- title:
--   Good Set: exists is Good superset
-- statement:
--   The Good Set construction uses the exists is Good superset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo.lean#L47-L75

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
noncomputable section
open GlobalTheory GlobalTheory.RSNonvan GlobalTheory.RSNonvan.GoodSet
variable {E : Type} [Field E] [NumberField E]
variable [IsTotallyComplex E]

theorem GlobalTheory.RSNonvan.GoodSet.exists_isGood_superset (T : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ T' : Finset (HeightOneSpectrum (𝓞 E)), T ⊆ T' ∧ IsGood T' := by sorry
