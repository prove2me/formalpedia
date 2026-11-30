-- Prove2me | Theorems.hex_a8.hex_ae.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_Pm_apply
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.Pm_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:13:45.252052+00:00
-- url     : https://prove2.me/theorems/a8ae1317-8a6c-4e07-b1a1-85b015428db0
-- title:
--   Phi CMin: Pm apply
-- statement:
--   The Phi CMin construction uses the Pm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean#L183-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean#L183-L184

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
variable {cj : E → E} (hcj : ∀ (φ : E →+* ℂ) (z : E), φ (cj z) = star (φ z))
include hcj

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.Pm_apply (η ζ : Y →ₗ[ℤ] ℝ) (a c : Y) :
    ((Pm hcj η ζ : SymB cj Y) : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a c = Pf E η ζ a c := by sorry
