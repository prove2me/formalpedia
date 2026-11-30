-- Prove2me | Theorems.hex_79.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_level_bound_of_third_hypothesis
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.level_bound_of_third_hypothesis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:05:50.043916+00:00
-- url     : https://prove2.me/theorems/798c6fe5-357e-56d5-9e04-2b34d33f7fb7
-- title:
--   H1: level bound of third hypothesis
-- statement:
--   The H1 construction uses the level bound of third hypothesis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/QBound.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/QBound.lean#L9-L29

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_75.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_QBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.level_bound_of_third_hypothesis {D : D7} {j : ℕ} (large₂ : SizeData₂ D) (H : WeightAlgebra.KHyp) (C2 A2 CR Bx : ℝ)
    (wL : WeightFamilies.Wt D j) (T : ℕ) (h3 : WeightAlgebra.H3 large₂ H C2 A2 CR Bx wL T) (hY : 2 ≤ WeightFamilies.dimY D j)
    (hD : 1 ≤ WeightAlgebra.DF wL) : ∀ i : Fin 2, 4 * WeightAlgebra.DF wL + 4 ≤ D.host.g i := by sorry
