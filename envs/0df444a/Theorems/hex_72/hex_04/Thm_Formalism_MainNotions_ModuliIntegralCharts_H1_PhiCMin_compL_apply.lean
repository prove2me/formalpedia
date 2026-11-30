-- Prove2me | Theorems.hex_72.hex_04.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_compL_apply
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.compL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:29.967517+00:00
-- url     : https://prove2.me/theorems/720473a3-49d3-5993-94cd-439d4e1676d0
-- title:
--   Phi CMin: comp L apply
-- statement:
--   The Phi CMin construction uses the comp L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean#L35-L35

import Definitions.hex_b6.hex_3b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinA
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.compL_apply (σ : E →+* ℂ) (a : Y) (η : Y →ₗ[ℤ] ℝ) : compL σ a η = comp η σ a := by sorry
