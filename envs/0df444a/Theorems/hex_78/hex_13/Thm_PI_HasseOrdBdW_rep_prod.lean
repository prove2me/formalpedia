-- Prove2me | Theorems.hex_78.hex_13.Thm_PI_HasseOrdBdW_rep_prod
-- name    : PI.HasseOrdBdW.rep_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:34.591342+00:00
-- url     : https://prove2.me/theorems/7813bb8a-9ed9-5ccb-93dd-3375c9049aab
-- title:
--   Hasse Ord Bd W: rep prod
-- statement:
--   The Hasse Ord Bd W construction uses the rep prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/OrthogonalSplitPolarizationVanishes.lean#L49-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/OrthogonalSplitPolarizationVanishes.lean#L49-L76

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

theorem PI.HasseOrdBdW.rep_prod (la : HeightOneSpectrum (𝓞 B.KO)) (y : X.Pt la) {N : ℕ} {wL wF : WeightFamilies.Wt D j}
    (w : Fin N → B.Cusp j wL) (d : ℝ) (hd : ∀ k, (d : EReal) ≤ X.vAt la y (X.inc wL (w k))) (e : Fin N → ℕ) :
    ∀ (s : Finset (Fin N)) (m : ℕ) (F : X.Forms), Rep X (addL wF wL m) F →
      Rep X (addL wF wL (m + ∑ k ∈ s, e k)) ((∏ k ∈ s, X.inc wL (w k) ^ e k) * F) ∧
      X.vAt la y F + ((((∑ k ∈ s, e k : ℕ) : ℝ) * d : ℝ) : EReal) ≤
        X.vAt la y ((∏ k ∈ s, X.inc wL (w k) ^ e k) * F) := by sorry
