-- Prove2me | Theorems.hex_ac.hex_14.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_genL_sum
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.genL_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:43:27.71788+00:00
-- url     : https://prove2.me/theorems/ac14649c-d7fb-5389-a80d-17ddf6b4d17e
-- title:
--   Self Conj Charts: gen L sum
-- statement:
--   The Self Conj Charts construction uses the gen L sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L141-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L141-L144

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.genL_sum {ι : Type} (s : Finset ι) (f : ι → PowerSeries C) :
    genL κ (∑ k ∈ s, f k) = ∑ k ∈ s, genL κ (f k) := by sorry
