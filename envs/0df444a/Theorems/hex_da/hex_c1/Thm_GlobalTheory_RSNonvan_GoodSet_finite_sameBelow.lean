-- Prove2me | Theorems.hex_da.hex_c1.Thm_GlobalTheory_RSNonvan_GoodSet_finite_sameBelow
-- name    : GlobalTheory.RSNonvan.GoodSet.finite_sameBelow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:57.348067+00:00
-- url     : https://prove2.me/theorems/dac1981a-f5df-5e1d-96fb-94b0f07a0ab0
-- title:
--   Good Set: finite same Below
-- statement:
--   The Good Set construction uses the finite same Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo.lean#L26-L43

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.RSNonvan.GoodSet.finite_sameBelow (u : HeightOneSpectrum (𝓞 E)) :
    {w' : HeightOneSpectrum (𝓞 E) | Ideal.comap (algebraMap ℤ (𝓞 E)) w'.asIdeal =
      Ideal.comap (algebraMap ℤ (𝓞 E)) u.asIdeal}.Finite := by sorry
