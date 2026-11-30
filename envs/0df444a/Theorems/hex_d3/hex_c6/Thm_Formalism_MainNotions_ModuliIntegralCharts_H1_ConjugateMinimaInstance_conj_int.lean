-- Prove2me | Theorems.hex_d3.hex_c6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_conj_int
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.conj_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:30:42.372976+00:00
-- url     : https://prove2.me/theorems/d3c692db-373a-5cda-8170-e074bb760012
-- title:
--   Conjugate Minima Instance: conj int
-- statement:
--   The Conjugate Minima Instance construction uses the conj int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ConjugateMinimaInstance.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ConjugateMinimaInstance.lean#L43-L44

import Definitions.hex_f3.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSpan
import Definitions.hex_80.hex_58.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinima
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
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
open Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance
open NumberField Formalism.MainNotions.ModuliIntegralCharts Formalism.BasicNotions

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.conj_int (D : D7) (c : 𝓞 D.host.E) : ∃ c' : 𝓞 D.host.E, (c' : D.host.E) = D.host.conj c := by sorry
