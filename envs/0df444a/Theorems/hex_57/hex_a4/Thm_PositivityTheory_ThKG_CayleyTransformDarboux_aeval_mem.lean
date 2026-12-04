-- Prove2me | Theorems.hex_57.hex_a4.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_aeval_mem
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.aeval_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:13:34.287729+00:00
-- url     : https://prove2.me/theorems/57a44630-690d-5410-9984-c453402471d0
-- title:
--   Cayley Transform Darboux: aeval mem
-- statement:
--   The Cayley Transform Darboux construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L37-L41

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.aeval_mem {M : Type} [AddCommGroup M] [Module ℂ M] {C : Module.End ℂ M} {V : Submodule ℂ M} (h : ∀ x ∈ V, C x ∈ V)
    (p : ℂ[X]) {x : M} (hx : x ∈ V) : aeval C p x ∈ V := by sorry
