-- Prove2me | Theorems.hex_5c.hex_98.Thm_GlobalTheory_ProdHaar_haar_prod
-- name    : GlobalTheory.ProdHaar.haar_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:00.292904+00:00
-- url     : https://prove2.me/theorems/5c9895f0-f86d-522f-8c74-e73d805ef72e
-- title:
--   Prod Haar: haar prod
-- statement:
--   The Prod Haar construction uses the haar prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSubgroupProductMeasureIsHaar.lean#L221-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSubgroupProductMeasureIsHaar.lean#L221-L275

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d8.hex_f0.Thm_GlobalTheory_BesselPeriodCompare_haar_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.ProdHaar
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}

theorem GlobalTheory.ProdHaar.haar_prod (hz : inWb k r z) (hT : 0 < Tz k r z) (μ ν : Measure (MtM (2 * r + k + 1)))
    (hμ : IsHaarOnM (UWset k r z) μ) (hν : IsHaarOnM (Nset k r) ν)
    (hμr : IsRightInvM (UWset k r z) μ) (hνr : IsRightInvM (Nset k r) ν)
    (hnorm : ∀ h ∈ UWset k r z, ∀ n ∈ Nset k r, h * n * h⁻¹ ∈ Nset k r)
    (hconj : ∀ h ∈ UWset k r z, ν.map (fun x : MtM (2 * r + k + 1) =>
      (fun i j => (h * Matrix.of x * h⁻¹) i j : MtM (2 * r + k + 1))) = ν) :
    IsHaarOnM (Sset k r z) ((μ.prod ν).map mulP) ∧ IsRightInvM (Sset k r z) ((μ.prod ν).map mulP) := by sorry
