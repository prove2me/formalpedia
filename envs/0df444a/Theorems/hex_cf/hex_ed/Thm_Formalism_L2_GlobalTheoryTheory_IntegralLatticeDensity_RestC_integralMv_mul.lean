-- Prove2me | Theorems.hex_cf.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_integralMv_mul
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.integralMv_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:17:24.726997+00:00
-- url     : https://prove2.me/theorems/cfed21a6-a3b8-5264-9714-a8fc36a0073c
-- title:
--   Rest C: integral Mv mul
-- statement:
--   The Rest C construction uses the integral Mv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ThirdClauseIntegralCombination.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ThirdClauseIntegralCombination.lean#L27-L31

import Mathlib
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Theorems.hex_09.hex_a3.Thm_Formalism_ELL_PadicLogarithmSubstitution_integralMv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.integralMv_mul {F G : MvPowerSeries σ ℂ_[p]} (hF : IntegralMv F) (hG : IntegralMv G) :
    IntegralMv (F * G) := by sorry
