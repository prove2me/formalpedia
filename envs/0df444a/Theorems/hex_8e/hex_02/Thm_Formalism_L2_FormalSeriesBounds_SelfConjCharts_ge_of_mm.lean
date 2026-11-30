-- Prove2me | Theorems.hex_8e.hex_02.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ge_of_mm
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.ge_of_mm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:42.34322+00:00
-- url     : https://prove2.me/theorems/8e024f03-83f9-5bff-a2ac-963e99e2a8c0
-- title:
--   Self Conj Charts: ge of mm
-- statement:
--   The Self Conj Charts construction uses the ge of mm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentityPlainChartOfThree.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentityPlainChartOfThree.lean#L56-L59

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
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

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.ge_of_mm {V : VF C} {a : C} (h : V.MM a) : V.Ge 0 a := by sorry
