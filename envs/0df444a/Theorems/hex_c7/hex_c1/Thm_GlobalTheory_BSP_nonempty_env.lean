-- Prove2me | Theorems.hex_c7.hex_c1.Thm_GlobalTheory_BSP_nonempty_env
-- name    : GlobalTheory.BSP.nonempty_env
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:51:27.261765+00:00
-- url     : https://prove2.me/theorems/c7c10abe-ad7f-5c1d-8a19-ad0ad3d8dbbe
-- title:
--   BSP: nonempty env
-- statement:
--   The BSP construction uses the nonempty env property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyBreuilKisinPrismCoproduct.lean#L231-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyBreuilKisinPrismCoproduct.lean#L231-L238

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ec.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularAndBoundedTorsionOfAdicTopologicalBasisStatement
import Definitions.hex_77.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDeltaOfPrismIdealEqSpanStatement
import Definitions.hex_91.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinHomOfUniformizerFrameStatement
import Definitions.hex_07.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomImageXDeltaZeroLiftsUniformizerStatement
import Definitions.hex_7f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismHomExtOfXStatement
import Definitions.hex_71.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNonZeroDivisorsOfInvertibleSpanSingletonStatement
import Definitions.hex_4d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EnvRingExistsStatement
import Definitions.hex_e0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaRingHomUniqueOfAdicTopologicalBasisStatement
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismHomMapIdealEqStatement
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinPrismCoproduct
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
open GlobalTheory.BSP.EnvCop

theorem GlobalTheory.BSP.nonempty_env : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B : Obj l ↥(OL K))
    (d p : B.A), IsFrame bk B d p → Nonempty (Env bk B d p) := by sorry
