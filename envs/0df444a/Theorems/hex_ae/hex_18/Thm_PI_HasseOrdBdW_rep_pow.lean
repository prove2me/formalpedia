-- Prove2me | Theorems.hex_ae.hex_18.Thm_PI_HasseOrdBdW_rep_pow
-- name    : PI.HasseOrdBdW.rep_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:37.215894+00:00
-- url     : https://prove2.me/theorems/ae18865c-1454-5759-8582-15e900d16ed9
-- title:
--   Hasse Ord Bd W: rep pow
-- statement:
--   The Hasse Ord Bd W construction uses the rep pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/OrthogonalSplitPolarizationVanishes.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/OrthogonalSplitPolarizationVanishes.lean#L23-L47

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_4d.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_OrthogonalSplitPolarizationVanishes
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
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
variable {X}

theorem PI.HasseOrdBdW.rep_pow (la : HeightOneSpectrum (𝓞 B.KO)) (y : X.Pt la) {wL wF : WeightFamilies.Wt D j} (x : B.Cusp j wL) (d : ℝ)
    (hd : (d : EReal) ≤ X.vAt la y (X.inc wL x)) :
    ∀ (a m : ℕ) (F : X.Forms), Rep X (addL wF wL m) F →
      Rep X (addL wF wL (m + a)) (X.inc wL x ^ a * F) ∧
      X.vAt la y F + (((a : ℝ) * d : ℝ) : EReal) ≤ X.vAt la y (X.inc wL x ^ a * F) := by sorry
