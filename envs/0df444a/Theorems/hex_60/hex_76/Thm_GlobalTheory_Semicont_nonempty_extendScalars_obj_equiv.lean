-- Prove2me | Theorems.hex_60.hex_76.Thm_GlobalTheory_Semicont_nonempty_extendScalars_obj_equiv
-- name    : GlobalTheory.Semicont.nonempty_extendScalars_obj_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:07:52.788968+00:00
-- url     : https://prove2.me/theorems/6076e8be-4d87-57d1-9e42-0fbb67dfafe9
-- title:
--   Semicont: nonempty extend Scalars obj equiv
-- statement:
--   The Semicont construction uses the nonempty extend Scalars obj equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L447-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L447-L452

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
open CategoryTheory Limits
universe v u₁ u₂

theorem GlobalTheory.Semicont.nonempty_extendScalars_obj_equiv {R : Type u₁} (A : Type u₂) [CommRing R]
    [CommRing A] [inst : Algebra R A] (M : ModuleCat.{v} R) :
    Nonempty ((ModuleCat.extendScalars (algebraMap R A)).obj M ≃ₗ[A] A ⊗[R] M) := by sorry
