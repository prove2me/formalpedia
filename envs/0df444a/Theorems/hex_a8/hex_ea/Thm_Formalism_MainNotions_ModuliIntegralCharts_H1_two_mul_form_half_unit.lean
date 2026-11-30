-- Prove2me | Theorems.hex_a8.hex_ea.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_two_mul_form_half_unit
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.two_mul_form_half_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:12:02.594051+00:00
-- url     : https://prove2.me/theorems/a8eabfaf-38f2-5027-b7e3-f1f7d72060e4
-- title:
--   H1: two mul form half unit
-- statement:
--   The H1 construction uses the two mul form half unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCSpan.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCSpan.lean#L16-L33

import Definitions.hex_c5.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSt
import Definitions.hex_f3.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSpan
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
open NumberField Formalism.MainNotions.ModuliIntegralCharts
variable {E : Type} [Field E] [NumberField E] {cj : E → E} {Y : Type} [AddCommGroup Y]
  [Module (𝓞 E) Y]

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.two_mul_form_half_unit (hcj : ∀ c : 𝓞 E, ∃ c' : 𝓞 E, (c' : E) = cj c) (w₀ : 𝓞 E)
    (hw : (w₀ : E) + cj w₀ = 1) (γ : SymB cj Y) (a : Y) :
    2 * (γ : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (w₀ • a) a = (γ : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a a := by sorry
