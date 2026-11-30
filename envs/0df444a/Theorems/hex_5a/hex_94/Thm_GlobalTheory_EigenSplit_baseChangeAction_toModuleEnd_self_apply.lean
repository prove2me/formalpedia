-- Prove2me | Theorems.hex_5a.hex_94.Thm_GlobalTheory_EigenSplit_baseChangeAction_toModuleEnd_self_apply
-- name    : GlobalTheory.EigenSplit.baseChangeAction_toModuleEnd_self_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:25:28.067689+00:00
-- url     : https://prove2.me/theorems/5a94a53c-33d0-5f9d-91d6-b7c40da2881e
-- title:
--   Eigen Split: base Change Action to Module End self apply
-- statement:
--   The Eigen Split construction uses the base Change Action to Module End self apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenspaceRankOneSpan.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenspaceRankOneSpan.lean#L8-L14

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_25.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
open GlobalTheory GlobalTheory.EigenSplit

theorem GlobalTheory.EigenSplit.baseChangeAction_toModuleEnd_self_apply {O R : Type} [CommRing O] [CommRing R] (a : O)
    (t : R ⊗[ℤ] O) :
    baseChangeAction R (Module.toModuleEnd ℤ O : O →+* Module.End ℤ O) a t = t * (1 ⊗ₜ a) := by sorry
