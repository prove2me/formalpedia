-- Prove2me | Theorems.hex_8c.hex_ff.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_van_hAt
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_van_hAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:42:10.387082+00:00
-- url     : https://prove2.me/theorems/8cffb125-b008-5c41-a7c3-0ef28bfa0fd6
-- title:
--   Self Conj Charts: gen van h At
-- statement:
--   The Self Conj Charts construction uses the gen van h At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L171-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L171-L187

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_van_hAt (X : RawChart C d I κ)
    (h0 : ∀ e : Fin 2 × κ →₀ ℕ, (∀ s ∈ e.support, s.1 ≠ 0) → MvPowerSeries.coeff e X.h = 0)
    {b : κ → MvPowerSeries (κ ⊕ Unit) C} (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    Van (Set.range (Sum.inl : κ → κ ⊕ Unit)) (hAt X (fun i => MvPowerSeries.X (Sum.inl i)) b) := by sorry
