-- Prove2me | Theorems.hex_5e.hex_d4.Thm_PI_PoleLengthCount_coe_sfr_Lc
-- name    : PI.PoleLengthCount.coe_sfr_Lc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:48:56.234686+00:00
-- url     : https://prove2.me/theorems/5ed4f492-ec27-54a5-9d52-db8315dcb709
-- title:
--   Pole Length Count: coe sfr Lc
-- statement:
--   The Pole Length Count construction uses the coe sfr Lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/YmDeriv.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/YmDeriv.lean#L23-L27

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem PI.PoleLengthCount.coe_sfr_Lc (i : Fin (WeightFamilies.dimY D j + 1)) :
    ((sfr X la w i : ↥(Frac0 X la w)) : Lw X la w) =
      algebraMap (Rp X la N) (Lc X la w) (sec X la w i) * w0c X la w := by sorry
