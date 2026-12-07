-- Prove2me | Theorems.hex_64.hex_db.Thm_GlobalTheory_PMon_Ram_norm_sub_lt_one_of_mem_inertia
-- name    : GlobalTheory.PMon.Ram.norm_sub_lt_one_of_mem_inertia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:12:28.656778+00:00
-- url     : https://prove2.me/theorems/64db69e6-aa02-5fb5-85b8-0f8d5b8349f5
-- title:
--   Ram: norm sub lt one of mem inertia
-- statement:
--   The Ram construction uses the norm sub lt one of mem inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSubLtOneOfMemInertia.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSubLtOneOfMemInertia.lean#L11-L31

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_40.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDetectedSubgroupTowerRatProofStatement
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproxComplexPadicCoboundaryAlgebraicIntegerStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_35.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfMemInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.norm_sub_lt_one_of_mem_inertia {l : ℕ} [Fact l.Prime] (K : FinExt l) (σ : ↥(GK K)) (hσ : σ ∈ IK K) :
    ∀ x : Om l, ‖x‖ ≤ 1 → ‖(σ : GQ l) x - x‖ < 1 := by sorry
