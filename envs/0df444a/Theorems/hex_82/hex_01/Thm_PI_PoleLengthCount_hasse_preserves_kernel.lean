-- Prove2me | Theorems.hex_82.hex_01.Thm_PI_PoleLengthCount_hasse_preserves_kernel
-- name    : PI.PoleLengthCount.hasse_preserves_kernel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:21:53.288163+00:00
-- url     : https://prove2.me/theorems/82016b8a-45dc-5e8c-8833-e8ec75108c50
-- title:
--   Pole Length Count: hasse preserves kernel
-- statement:
--   The Pole Length Count construction uses the hasse preserves kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/Vanish.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/Vanish.lean#L19-L20

import Definitions.hex_ad.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_AssembleAlt
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
import Definitions.hex_bc.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Vanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PI.PoleLengthCount.hasse_preserves_kernel (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) : HKPres G la := by sorry
