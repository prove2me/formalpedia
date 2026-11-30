-- Prove2me | Theorems.hex_c1.hex_2e.Thm_PI_HasseOrdBdW_taySec
-- name    : PI.HasseOrdBdW.taySec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:35.178338+00:00
-- url     : https://prove2.me/theorems/c12e2552-520b-54f4-9d80-1d409848f161
-- title:
--   Hasse Ord Bd W: tay Sec
-- statement:
--   The Hasse Ord Bd W construction uses the tay Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/CompositionalInverseSymm.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/CompositionalInverseSymm.lean#L30-L53

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_70.hex_2e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TayInvPow
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps MvPowerSeries
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem PI.HasseOrdBdW.taySec : tayLc X la w (s0 X la w) =
    MvPowerSeries.C (s0 X la w) +
      (Finsupp.equivFunOnFinite.symm (cS X la w)).sum (fun p a => MvPowerSeries.C a * MvPowerSeries.X p) := by sorry
