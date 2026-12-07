-- Prove2me | Theorems.hex_71.hex_d6.Thm_GlobalTheory_T_breuilKisinDatum_structureMap_injective
-- name    : GlobalTheory.T.breuilKisinDatum_structureMap_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:50.65673+00:00
-- url     : https://prove2.me/theorems/71d6f206-50b0-5c6b-9c2f-b7b6d7d6f7a6
-- title:
--   T: breuil Kisin Datum structure Map injective
-- statement:
--   The T construction uses the breuil Kisin Datum structure Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDatumStructureMapInjectiveStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDatumStructureMapInjectiveStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDatumStructureMapInjective
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_f0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDatumStructureMapInjectiveStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.breuilKisinDatum_structureMap_injective : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), Function.Injective bk.ev := by sorry
