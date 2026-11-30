-- Prove2me | Theorems.hex_b1.hex_7e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_formOf_mem
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.formOf_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:36.379134+00:00
-- url     : https://prove2.me/theorems/b17ef14c-020f-5bda-b3f7-47702ef718c8
-- title:
--   H1: form Of mem
-- statement:
--   The H1 construction uses the form Of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCTie.lean#L91-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCTie.lean#L91-L106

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

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.formOf_mem (cj : E → E) (f : ((ι × ι → ℤ) ⧸ annS b cj) →ₗ[ℤ] ℤ) :
    formOf b (f ∘ₗ (annS b cj).mkQ) ∈ SymB cj Y := by sorry
