-- Prove2me | Theorems.hex_7a.hex_80.Thm_GlobalTheory_PMon_Gauss_tc_injective
-- name    : GlobalTheory.PMon.Gauss.tc_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:24.326481+00:00
-- url     : https://prove2.me/theorems/7a80eca8-be25-5715-9cb7-91c785d1a89c
-- title:
--   Gauss: tc injective
-- statement:
--   The Gauss construction uses the tc injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerPowEqOfFrobeniusRatio.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerPowEqOfFrobeniusRatio.lean#L16-L32

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerFurther
import Definitions.hex_85.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisMulEqZeroStatement
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationRadiusLawsStatement
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjective
import Definitions.hex_c3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapAinfInvPrimeBdRPlusInjective
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlus
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerPowEqOfFrobeniusRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss

theorem GlobalTheory.PMon.Gauss.tc_injective (l : ℕ) [Fact l.Prime] : Function.Injective (tc l) := by sorry
