-- Prove2me | Theorems.hex_5b.hex_e0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_EtFactor_phiF_le
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.EtFactor.phiF_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:25.476127+00:00
-- url     : https://prove2.me/theorems/5be023cb-a98d-544e-af82-283d1c96dfd7
-- title:
--   Et Factor: phi F le
-- statement:
--   The Et Factor construction uses the phi F le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/EtValLink.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/EtValLink.lean#L69-L85

import Definitions.hex_da.hex_24.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETExSt
import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_EtValLink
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
open NumberField Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
attribute [instance] EtFactor.cr EtFactor.dom EtFactor.dvr EtFactor.modX EtFactor.fF EtFactor.aF

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.EtFactor.phiF_le {E : Type} [Field E] [NumberField E] {cj : E → E}
    (hcj : ∀ c : 𝓞 E, ∃ c' : 𝓞 E, (c' : E) = cj c) (w₀ : 𝓞 E) (hw : (w₀ : E) + cj w₀ = 1)
    (hP : ETPointStatement) (f : EtFactor E cj) : ((f.phiF : ℝ) : EReal) ≤ f.sumV := by sorry
