-- Prove2me | Theorems.hex_cc.hex_6e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_formOf_apply
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.formOf_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:55:26.69305+00:00
-- url     : https://prove2.me/theorems/cc6e5466-1789-5a13-88eb-9f6e0645124e
-- title:
--   H1: form Of apply
-- statement:
--   The H1 construction uses the form Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCTie.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCTie.lean#L88-L89

import Mathlib
import Definitions.hex_c5.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSt
import Definitions.hex_d4.hex_75.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCTie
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
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ Y)

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.formOf_apply (f : (ι × ι → ℤ) →ₗ[ℤ] ℤ) (x y : Y) :
    formOf b f x y = ((f (coordT b x y) : ℤ) : ℝ) := by sorry
