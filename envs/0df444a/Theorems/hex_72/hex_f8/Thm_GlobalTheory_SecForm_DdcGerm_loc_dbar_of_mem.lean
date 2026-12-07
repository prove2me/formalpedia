-- Prove2me | Theorems.hex_72.hex_f8.Thm_GlobalTheory_SecForm_DdcGerm_loc_dbar_of_mem
-- name    : GlobalTheory.SecForm.DdcGerm.loc_dbar_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:21:31.143032+00:00
-- url     : https://prove2.me/theorems/72f8a156-7bfd-5ac4-963e-ac533d7b477e
-- title:
--   Ddc Germ: loc dbar of mem
-- statement:
--   The Ddc Germ construction uses the loc dbar of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqOfLocalEq.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqOfLocalEq.lean#L28-L31

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.DdcGerm

theorem GlobalTheory.SecForm.DdcGerm.loc_dbar_of_mem {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (α : A.Fld) (i : A.ι) {v : V n}
    (hv : v ∈ (A.e i).target) : A.loc (A.dbar α) i v = dbarAt (A.loc α i) v := by sorry
