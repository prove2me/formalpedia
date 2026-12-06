-- Prove2me | Theorems.hex_76.hex_5b.Thm_GlobalTheory_OEStable_frob
-- name    : GlobalTheory.OEStable.frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:42:55.73233+00:00
-- url     : https://prove2.me/theorems/765bc774-76e3-5d0d-99ca-58e46a6c20d8
-- title:
--   OEStable: frob
-- statement:
--   The OEStable construction uses the frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinOEStabilityProperties.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinOEStabilityProperties.lean#L77-L86

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFactsStatement
import Definitions.hex_37.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueTiltInjectiveRetractStatement
import Definitions.hex_a7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentFieldStatement
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfectStatement
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEStabilityProperties
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.OEStable
variable {l : ℕ} [hl : Fact l.Prime]
variable {K : FinExt l} (bk : BK K)

theorem GlobalTheory.OEStable.frob (w : WCb l) (hw : w ∈ bk.OE) : frobW l w ∈ bk.OE := by sorry
