-- Prove2me | Theorems.hex_6a.hex_70.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_KAVal_single_add_single_at
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal.single_add_single_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:26:17.820139+00:00
-- url     : https://prove2.me/theorems/6a70ff4e-0054-5d1b-8f81-55ac4f1971f2
-- title:
--   KAVal: single add single at
-- statement:
--   The KAVal construction uses the single add single at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/KillAddVal.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/KillAddVal.lean#L57-L59

import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
import Definitions.hex_03.hex_45.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffPolyAdd
import Definitions.hex_9e.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PartialDerivativeExponent
import Definitions.hex_a9.hex_7c.Def_ReciprocityTheory_ReductiveGroups_Models_FiniteGeneration_FiniteGenerationProofs_SolveV
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_KillAddFin
import Definitions.hex_29.hex_02.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal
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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal
variable {S : Type} [CommRing S] {N : ℕ}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal.single_add_single_at (a b x : Fin 1 × Fin N) :
    (Finsupp.single a 1 + Finsupp.single b 1 : Fin 1 × Fin N →₀ ℕ) x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by sorry
