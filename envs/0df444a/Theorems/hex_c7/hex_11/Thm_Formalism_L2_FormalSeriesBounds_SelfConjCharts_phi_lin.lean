-- Prove2me | Theorems.hex_c7.hex_11.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_phi_lin
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.phi_lin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:24:01.262312+00:00
-- url     : https://prove2.me/theorems/c711c581-945f-5a99-8977-b3ef0b8c52b7
-- title:
--   Self Conj Charts: phi lin
-- statement:
--   The Self Conj Charts construction uses the phi lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentityPlainChartOfThree.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentityPlainChartOfThree.lean#L37-L54

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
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
open MaximalIdealCongruence
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.phi_lin (X : RawChart C d I κ) (l : ℕ) (hl : 0 < l) (ζ : C) {γ δ : κ → PowerSeries C}
    (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0) {ι : Type} [Fintype ι] (m : ι → C) (u : ι → κ → C) :
    phi X l ζ γ δ (fun i => ∑ q, m q * u q i) = ∑ q, m q • phi X l ζ γ δ (u q) := by sorry
