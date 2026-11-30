-- Prove2me | Theorems.hex_b6.hex_1d.Thm_GlobalTheory_T_dvr_matrix_proj_preimage_alt
-- name    : GlobalTheory.T.dvr_matrix_proj_preimage_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:07:22.884912+00:00
-- url     : https://prove2.me/theorems/b61de26f-ee92-48be-ab67-3da15a3831f2
-- title:
--   T: dvr matrix proj preimage alt
-- statement:
--   The T construction uses the dvr matrix proj preimage alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrMatrixProjPreimageStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrMatrixProjPreimageStatement.lean#L7-L8

import Mathlib
import Definitions.hex_73.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrMatrixProjPreimage
import Mathlib
import Definitions.hex_d4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrMatrixProjPreimageStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dvr_matrix_proj_preimage_alt : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] (n : Type) [Fintype n] [DecidableEq n] (S : Submodule K (n → K)), ∃ P : Matrix n n O, (∀ v : n → O, (fun i => algebraMap O K ((P.mulVec v) i)) ∈ S) ∧ ∀ u : n → O, (fun i => algebraMap O K (u i)) ∈ S → P.mulVec u = u := by sorry
