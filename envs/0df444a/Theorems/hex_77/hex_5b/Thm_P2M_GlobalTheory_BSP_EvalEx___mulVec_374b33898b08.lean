-- Prove2me | Theorems.hex_77.hex_5b.Thm_P2M_GlobalTheory_BSP_EvalEx___mulVec_374b33898b08
-- name    : P2M_GlobalTheory_BSP_EvalEx___mulVec_374b33898b08
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:31:42.335852+00:00
-- url     : https://prove2.me/theorems/775b0f07-bd59-501f-a6e4-f491c43be0a0
-- title:
--   P2 M Global Theory BSP Eval Ex   mul Vec 374b33898b08: P2 M Global Theory BSP Eval Ex   mul Vec 374b33898b08
-- statement:
--   The P2 M Global Theory BSP Eval Ex   mul Vec 374b33898b08 construction uses the P2 M Global Theory BSP Eval Ex   mul Vec 374b33898b08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsStratifiedPhiModuleValue.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsStratifiedPhiModuleValue.lean#L49-L52

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearProjectiveModuleComposeStatement
import Definitions.hex_8f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProjectiveDescentPrismCoverStatement
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableAndCoverPrismHomOfPushoutStatement
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_01.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedCoordinatesOfPrismCoverStatement
import Definitions.hex_dd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedPhiModuleValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.EvalEx

theorem P2M_GlobalTheory_BSP_EvalEx___mulVec_374b33898b08 {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {d : ℕ} (S : Strat bk d) {B : Obj l ↥(OL K)}
    (f g h : Hom bk.prism B) (v : Fin d → B.A) :
    (S.ε f g).mulVec ((S.ε g h).mulVec v) = (S.ε f h).mulVec v := by sorry

alias «GlobalTheory».«BSP».«EvalEx».«ε_mulVec» := P2M_GlobalTheory_BSP_EvalEx___mulVec_374b33898b08
