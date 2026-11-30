-- Prove2me | Theorems.hex_6d.hex_f3.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_mem_annS
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.mem_annS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:55:31.469866+00:00
-- url     : https://prove2.me/theorems/6df3d865-a01d-5d26-bd74-73ebc41645eb
-- title:
--   H1: mem ann S
-- statement:
--   The H1 construction uses the mem ann S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCTie.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCTie.lean#L62-L64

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

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.mem_annS (cj : E → E) (n : ι × ι → ℤ) :
    n ∈ annS b cj ↔ ∀ β : SymB cj Y, evB b (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) n = 0 := by sorry
