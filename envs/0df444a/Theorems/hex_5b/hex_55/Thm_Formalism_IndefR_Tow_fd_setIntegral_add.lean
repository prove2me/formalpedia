-- Prove2me | Theorems.hex_5b.hex_55.Thm_Formalism_IndefR_Tow_fd_setIntegral_add
-- name    : Formalism.IndefR.Tow.fd_setIntegral_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:18:00.547048+00:00
-- url     : https://prove2.me/theorems/5b55b5c2-3a67-48e5-97c6-3e8fa9b2b354
-- title:
--   Tow: fd set Integral add
-- statement:
--   The Tow construction uses the fd set Integral add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/FdSetIntegralCharEqZero.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/FdSetIntegralCharEqZero.lean#L42-L55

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
variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V]
  [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {Λ : AddSubgroup V} [Countable Λ] {𝓕 : Set V}

theorem Formalism.IndefR.Tow.fd_setIntegral_add (h𝓕 : IsAddFundamentalDomain Λ 𝓕 μ) {f : V → ℂ}
    (hf : ∀ g ∈ Λ, ∀ x, f (g + x) = f x) (a : V) :
    ∫ x in 𝓕, f (x + a) ∂μ = ∫ x in 𝓕, f x ∂μ := by sorry
