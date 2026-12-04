-- Prove2me | Theorems.hex_d7.hex_48.Thm_GlobalTheory_ProdFlatten_pr_congr
-- name    : GlobalTheory.ProdFlatten.pr_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:49:50.394817+00:00
-- url     : https://prove2.me/theorems/d7485454-fe4b-57fe-8e03-eb45222a11bd
-- title:
--   Prod Flatten: pr congr
-- statement:
--   The Prod Flatten construction uses the pr congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParabolicInductionInStagesProductOfProducts.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParabolicInductionInStagesProductOfProducts.lean#L95-L99

import Mathlib
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.ProdReorder
open GlobalTheory GlobalTheory.ProdFlatten
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [instance] BR.ac BR.smul

theorem GlobalTheory.ProdFlatten.pr_congr {a b N : ℕ} {x : Fin a → IrrGL k} {z : Fin b → IrrGL k} (h : List.ofFn x = List.ofFn z)
    (hx : ∑ i, (x i).1 = N) (hz : ∑ i, (z i).1 = N) : Iso (pr x hx) (pr z hz) := by sorry
