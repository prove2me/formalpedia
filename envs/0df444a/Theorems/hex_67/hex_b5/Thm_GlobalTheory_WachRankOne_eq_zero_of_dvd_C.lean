-- Prove2me | Theorems.hex_67.hex_b5.Thm_GlobalTheory_WachRankOne_eq_zero_of_dvd_C
-- name    : GlobalTheory.WachRankOne.eq_zero_of_dvd_C
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:33:34.310219+00:00
-- url     : https://prove2.me/theorems/67b57e3b-18ed-43d0-9b6a-57db92c43d9b
-- title:
--   Wach Rank One: eq zero of dvd C
-- statement:
--   The Wach Rank One construction uses the eq zero of dvd C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNoetherianRingOL.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNoetherianRingOL.lean#L82-L92

import Mathlib
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.WachUse Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.SenLines
open GlobalTheory GlobalTheory.WachRankOne
variable {O : Type} [CommRing O] [IsDomain O]
variable {ι : Type} (J : O⟦X⟧ →ₐ[O] O⟦X⟧) (hJ : Function.Injective J) (S : Finset ι)
  (d : ι → (O⟦X⟧ →ₐ[O] O⟦X⟧)) (hr : ∀ a, (∃ b, J b = a) ↔ ∀ δ ∈ S, d δ a = a)
include hJ hr

theorem GlobalTheory.WachRankOne.eq_zero_of_dvd_C (c : O) (h : J X ∣ C c) : c = 0 := by sorry
