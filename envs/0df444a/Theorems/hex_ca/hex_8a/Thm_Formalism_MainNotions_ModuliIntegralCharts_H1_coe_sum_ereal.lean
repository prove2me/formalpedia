-- Prove2me | Theorems.hex_ca.hex_8a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_coe_sum_ereal
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.coe_sum_ereal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:25.514133+00:00
-- url     : https://prove2.me/theorems/ca8a5fa3-8011-556e-a7b8-cb2e37012709
-- title:
--   H1: coe sum ereal
-- statement:
--   The H1 construction uses the coe sum ereal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/EtValLink.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/EtValLink.lean#L62-L67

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

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.coe_sum_ereal {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by sorry
