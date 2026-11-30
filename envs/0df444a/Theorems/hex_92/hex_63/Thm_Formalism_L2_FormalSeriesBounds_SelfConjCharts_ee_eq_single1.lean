-- Prove2me | Theorems.hex_92.hex_63.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ee_eq_single1
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.ee_eq_single1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:19:22.215574+00:00
-- url     : https://prove2.me/theorems/92634d23-d6e2-45d1-9a50-6ec480a328da
-- title:
--   Self Conj Charts: ee eq single1
-- statement:
--   The Self Conj Charts construction uses the ee eq single1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L97-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L97-L107

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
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

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.ee_eq_single1 {a b k : ℕ} : ee a b = Finsupp.single 1 k ↔ a = 0 ∧ b = k := by sorry
