-- Prove2me | Theorems.hex_49.hex_3a.Thm_PI_HJP_H_mul
-- name    : PI.HJP.H_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:24:54.802222+00:00
-- url     : https://prove2.me/theorems/493a6c8a-23d5-4157-ab2e-1104ec3bab2e
-- title:
--   HJP: H mul
-- statement:
--   The HJP construction uses the H mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseJacobsonPowers/SfrMulMemJHfr.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseJacobsonPowers/SfrMulMemJHfr.lean#L23-L25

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

theorem PI.HJP.H_mul (β : Idx D j N →₀ ℕ) (x y : Lw X la w) :
    H X la w β (x * y) = ∑ q ∈ antidiagonal β, H X la w q.1 x * H X la w q.2 y := by sorry
