-- Prove2me | Theorems.hex_a9.hex_ab.Thm_GlobalTheory_dvr_matrix_proj_preimage
-- name    : GlobalTheory.dvr_matrix_proj_preimage
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:02:54.337204+00:00
-- url     : https://prove2.me/theorems/a9abe205-c7f6-4bf1-ac85-c6fe87bbcce2
-- title:
--   Global Theory: dvr matrix proj preimage
-- statement:
--   The Global Theory construction uses the dvr matrix proj preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrMatrixProjPreimage.lean#L7-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrMatrixProjPreimage.lean#L7-L54

import Mathlib
import Definitions.hex_73.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrMatrixProjPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.dvr_matrix_proj_preimage (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] (n : Type) [Fintype n] [DecidableEq n]
    (S : Submodule K (n → K)) :
    ∃ P : Matrix n n O, (∀ v : n → O, (fun i => algebraMap O K ((P.mulVec v) i)) ∈ S) ∧
      ∀ u : n → O, (fun i => algebraMap O K (u i)) ∈ S → P.mulVec u = u := by sorry
