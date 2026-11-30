-- Prove2me | Theorems.hex_4e.hex_4e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_const_eq
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.const_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:29:37.440503+00:00
-- url     : https://prove2.me/theorems/4e4e65fc-a37c-59e7-96bd-ce73e30fa367
-- title:
--   H1: const eq
-- statement:
--   The H1 construction uses the const eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinima.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinima.lean#L13-L25

import Definitions.hex_1d.hex_9e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinK
import Definitions.hex_fc.hex_c7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinD
import Definitions.hex_f3.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSpan
import Definitions.hex_80.hex_58.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinima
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
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts Matrix PhiCMin

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.const_eq (E : Type) [Field E] [NumberField E] :
    ((((discr E).natAbs : ℝ) ^ 2)⁻¹) ^ ((1 : ℝ) / finrank ℚ E) *
      |(discr E : ℝ)| ^ ((2 : ℝ) / finrank ℚ E) = 1 := by sorry
