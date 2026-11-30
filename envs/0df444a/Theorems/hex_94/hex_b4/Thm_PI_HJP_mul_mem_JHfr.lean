-- Prove2me | Theorems.hex_94.hex_b4.Thm_PI_HJP_mul_mem_JHfr
-- name    : PI.HJP.mul_mem_JHfr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:29.318991+00:00
-- url     : https://prove2.me/theorems/94b4941d-b55b-5e45-a63c-f11f4ecb171d
-- title:
--   HJP: mul mem JHfr
-- statement:
--   The HJP construction uses the mul mem JHfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseJacobsonPowers/SfrMulMemJHfr.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseJacobsonPowers/SfrMulMemJHfr.lean#L46-L48

import Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.HJP
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem PI.HJP.mul_mem_JHfr {u : WeightFamilies.Wt D j} {a : ℕ} {c y : Lw X la w} (hc : c ∈ Hfr X la w (wt0 D j))
    (hy : y ∈ JHfr X la w u a) : c * y ∈ JHfr X la w u a := by sorry
