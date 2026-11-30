-- Prove2me | Theorems.hex_82.hex_be.Thm_PI_UnitaryGroupMassFormula_HassePresH_hasse_frac_eq
-- name    : PI.UnitaryGroupMassFormula.HassePresH.hasse_frac_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:03:09.540545+00:00
-- url     : https://prove2.me/theorems/82bece5f-c52d-5611-a146-f0f8d0d74bf2
-- title:
--   Hasse Pres H: hasse frac eq
-- statement:
--   The Hasse Pres H construction uses the hasse frac eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseDerivativeFiltration/HasseMemHfr.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseDerivativeFiltration/HasseMemHfr.lean#L12-L40

import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_55.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseDerivativeFiltration_HasseMemHfr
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HassePresH
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem PI.UnitaryGroupMassFormula.HassePresH.hasse_frac_eq (β : Idx D j N →₀ ℕ) (K : ℕ) (G : Rp X la N) (y : Lw X la w)
    (hy : y = frac X la w K G) :
    @id (Lw X la w) (hasse X la w β y) = frac X la w K (hasseRp X la N β G) -
      ∑ q ∈ (antidiagonal β).erase (0, β),
        frac X la w K (hasseRp X la N q.1 (sec X la w 0 ^ K)) * @id (Lw X la w) (hasse X la w q.2 y) := by sorry
