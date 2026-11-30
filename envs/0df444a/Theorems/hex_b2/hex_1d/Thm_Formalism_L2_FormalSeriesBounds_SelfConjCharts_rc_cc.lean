-- Prove2me | Theorems.hex_b2.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_rc_cc
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.rc_cc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:33:13.362918+00:00
-- url     : https://prove2.me/theorems/b21d5665-d40e-5edc-a7fe-862500a9d3f5
-- title:
--   Self Conj Charts: rc cc
-- statement:
--   The Self Conj Charts construction uses the rc cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AlongCvSmul.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AlongCvSmul.lean#L90-L94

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

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.rc_cc {γ : κ → PowerSeries C} (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) (c : C) (i : κ) :
    PowerSeries.constantCoeff (rc c γ i) = 0 := by sorry
