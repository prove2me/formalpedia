-- Prove2me | Theorems.hex_7e.hex_ce.Thm_Formalism_IndefR_Tow_fd_measure_le_of_cover
-- name    : Formalism.IndefR.Tow.fd_measure_le_of_cover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:10:33.922851+00:00
-- url     : https://prove2.me/theorems/7ecea9ae-155a-58b9-b60c-7fab87bef5ac
-- title:
--   Tow: fd measure le of cover
-- statement:
--   The Tow construction uses the fd measure le of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/FdSetIntegralCharEqZero.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/FdSetIntegralCharEqZero.lean#L14-L31

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Tow

theorem Formalism.IndefR.Tow.fd_measure_le_of_cover {V : Type*} [AddCommGroup V] [MeasurableSpace V] {μ : Measure V}
    {Λ : AddSubgroup V} [Countable Λ] [MeasurableConstVAdd Λ V] [VAddInvariantMeasure Λ V μ] {𝓕 : Set V}
    (h𝓕 : IsAddFundamentalDomain Λ 𝓕 μ) {K : Set V}
    (hK : ∀ y, ∃ g ∈ Λ, g + y ∈ K) : μ 𝓕 ≤ μ K := by sorry
