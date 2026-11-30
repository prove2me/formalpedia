-- Prove2me | Theorems.hex_4a.hex_7d.Thm_PI_HJP_main
-- name    : PI.HJP.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:50.519476+00:00
-- url     : https://prove2.me/theorems/4a7d75d0-0e23-5e85-b1d7-0414f3b0dcad
-- title:
--   HJP: main
-- statement:
--   The HJP construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseJacobsonPowers/SfrMulMemJHfr.lean#L54-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseJacobsonPowers/SfrMulMemJHfr.lean#L54-L109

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

theorem PI.HJP.main (hP : PI.HassePresH) (u : WeightFamilies.Wt D j) (a : ℕ) :
    ∀ (β : Idx D j N →₀ ℕ) (x : Lw X la w), x ∈ JHfr X la w u a →
      H X la w β x ∈ JHfr X la w u (a - Finsupp.degree β) := by sorry
