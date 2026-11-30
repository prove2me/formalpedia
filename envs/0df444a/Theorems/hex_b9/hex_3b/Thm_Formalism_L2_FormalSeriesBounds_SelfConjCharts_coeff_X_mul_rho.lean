-- Prove2me | Theorems.hex_b9.hex_3b.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_X_mul_rho
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.coeff_X_mul_rho
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:10.817399+00:00
-- url     : https://prove2.me/theorems/b93b7ec3-1bc6-57d4-ac78-234b1897bc36
-- title:
--   Self Conj Charts: coeff X mul rho
-- statement:
--   The Self Conj Charts construction uses the coeff X mul rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L178-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L178-L184

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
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
open MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.coeff_X_mul_rho (i : κ) (F : MvPowerSeries κ C) (e : Fin 2 × κ →₀ ℕ) (h : e (1, i) = 0) :
    coeff e (MvPowerSeries.X ((1 : Fin 2), i) * rho F) = 0 := by sorry
