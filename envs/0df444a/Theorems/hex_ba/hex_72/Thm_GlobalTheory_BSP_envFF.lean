-- Prove2me | Theorems.hex_ba.hex_72.Thm_GlobalTheory_BSP_envFF
-- name    : GlobalTheory.BSP.envFF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:00.810789+00:00
-- url     : https://prove2.me/theorems/ba72d46c-0296-5382-9a08-645dfce4db24
-- title:
--   BSP: env FF
-- statement:
--   The BSP construction uses the env FF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPrismCoproductFaithfullyFlatModAdicPo.lean#L26-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPrismCoproductFaithfullyFlatModAdicPo.lean#L26-L41

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismHomMapIdealEqStatement
import Definitions.hex_67.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicTopologicalBasisBasisModPowStatement
import Definitions.hex_61.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCoproductFaithfullyFlatModAdicPo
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
open GlobalTheory.BSP.EnvFF

theorem GlobalTheory.BSP.envFF : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B : Obj l ↥(OL K)) (t p : B.A)
    (En : Env bk B t p) (m : ℕ), (qmap En.inl m).FaithfullyFlat := by sorry
