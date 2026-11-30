-- Prove2me | Theorems.hex_74.hex_69.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_kmul
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.kmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:41:38.723998+00:00
-- url     : https://prove2.me/theorems/746958a9-3353-4d89-bbb0-6236cbb76822
-- title:
--   Self Conj Charts: kmul
-- statement:
--   The Self Conj Charts construction uses the kmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AlongCvSmul.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AlongCvSmul.lean#L38-L52

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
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
open MaximalIdealCongruence MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.kmul {f g : MvPowerSeries (Fin 2) C} {a b : ℕ} (hf : ∀ i j, j < a → coeff (ee i j) f = 0)
    (hg : ∀ i j, j < b → coeff (ee i j) g = 0) (i j : ℕ) (h : j < a + b) : coeff (ee i j) (f * g) = 0 := by sorry
