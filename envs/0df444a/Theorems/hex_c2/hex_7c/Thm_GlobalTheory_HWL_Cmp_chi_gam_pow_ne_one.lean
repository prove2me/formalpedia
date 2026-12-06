-- Prove2me | Theorems.hex_c2.hex_7c.Thm_GlobalTheory_HWL_Cmp_chi_gam_pow_ne_one
-- name    : GlobalTheory.HWL.Cmp.chi_gam_pow_ne_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:04:45.510275+00:00
-- url     : https://prove2.me/theorems/c27cd24c-5ddc-5546-a0f0-a1be61d51c9a
-- title:
--   Cmp: chi gam pow ne one
-- statement:
--   The Cmp construction uses the chi gam pow ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChiGamPowNeOne.lean#L176-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChiGamPowNeOne.lean#L176-L191

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCoeffOne
import Definitions.hex_a5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesDataLevIsExpansionAtZetaStatement
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxUnramifiedActsOnLetterIdempotentImageStatement
import Definitions.hex_71.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansionsStatement
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModulePeriodMapToBcrisStatement
import Definitions.hex_f8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachLatticeMatricesGammaPhiStatement
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesEqCOfSubstFixedNotRootOfUnityStatement
import Definitions.hex_42.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiltrationEstimateExpansionTensorBdRComponentStatement
import Definitions.hex_68.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDiscStatement
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvaluationConvergentSeriesBcrisStatement
import Definitions.hex_6b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeFreeOfCrystallineStatement
import Definitions.hex_da.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeAinfSandwichInvertPiStatement
import Definitions.hex_5b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBeta
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiGamPowNeOne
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
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct

theorem GlobalTheory.HWL.Cmp.chi_gam_pow_ne_one {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K : FinExt l} {s : ℕ} {LL : FinExt l}
    (hG : Good K s LL) (Γ : GamS P K s LL) (k : ℕ) (hk : 0 < k) :
    algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ Γ.gam : ↥(OL LL)) ^ k ≠ 1 := by sorry
