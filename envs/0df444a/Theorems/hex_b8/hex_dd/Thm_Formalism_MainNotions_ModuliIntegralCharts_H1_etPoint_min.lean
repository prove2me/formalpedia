-- Prove2me | Theorems.hex_b8.hex_dd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_etPoint_min
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.etPoint_min
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:33:28.048631+00:00
-- url     : https://prove2.me/theorems/b8dd9b75-a595-44fd-b6d3-a989ecdf741a
-- title:
--   H1: et Point min
-- statement:
--   The H1 construction uses the et Point min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ETPoint.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ETPoint.lean#L12-L22

import Definitions.hex_ac.hex_05.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETSpan
import Definitions.hex_f3.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSpan
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField Formalism.MainNotions.ModuliIntegralCharts ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Out IsLocalRing

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.etPoint_min {X : Type} [AddCommGroup X] (Q : X → ℤ) (hQ : ∀ a, 0 ≤ Q a) (y : X) (R' : ℕ) :
    ∃ z : X, ∀ z' : X, Q (y + R' • z) ≤ Q (y + R' • z') := by sorry
