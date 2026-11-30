-- Prove2me | Theorems.hex_77.hex_45.Thm_PoleLengthBounds_one_eq_sum_wfr
-- name    : PoleLengthBounds.one_eq_sum_wfr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:12.109871+00:00
-- url     : https://prove2.me/theorems/77452c17-6473-5164-9528-400a7d6296fe
-- title:
--   Pole Length Bounds: one eq sum wfr
-- statement:
--   The Pole Length Bounds construction uses the one eq sum wfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/Column.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/Column.lean#L48-L58

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_ac.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Column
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PoleLengthBounds.one_eq_sum_wfr (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) :
    (1 : ↥(Frac0 X la G.w)) = ∑ k, (algebraMap (Op X la G.N) (Kp X la G.N) (Tv X la G.N (0, k))) • wfr G la k := by sorry
