-- Prove2me | Theorems.hex_60.hex_4c.Thm_GlobalTheory_HWL_Cmp_PerMap_act_inj
-- name    : GlobalTheory.HWL.Cmp.PerMap.act_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:36:37.250076+00:00
-- url     : https://prove2.me/theorems/604c964e-933c-5636-be19-9865cfdf19e6
-- title:
--   Per Map: act inj
-- statement:
--   The Per Map construction uses the act inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachModulePeriodMapToBcris.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachModulePeriodMapToBcris.lean#L69-L71

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_31.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModulePeriodMapToBcris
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
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {B : Type} [CommRing B] [Algebra Qp B]
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    (β : RA →+* LL ⊗[Qp] B) (hβ : ∀ (o : O) (r : RA), β (o • r) = algebraMap O LL o • β r)
variable (inclR : RA →ₐ[O] RW)
variable {β hβ inclR}

theorem GlobalTheory.HWL.Cmp.PerMap.act_inj (T : LocLat G Qp LL O) {u : LL ⊗[Qp] B} (hu : IsUnit u) {z z' : T.V ⊗[Qp] B}
    (h : actS T.V B u z = actS T.V B u z') : z = z' := by sorry
