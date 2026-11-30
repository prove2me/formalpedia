-- Prove2me | Theorems.hex_4e.hex_15.Thm_GlobalTheory_Semicont_nonempty_homology_map_extendScalars_equiv
-- name    : GlobalTheory.Semicont.nonempty_homology_map_extendScalars_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:06:58.789231+00:00
-- url     : https://prove2.me/theorems/4e1561d3-257d-549f-8bac-2b7c9b71e2d3
-- title:
--   Semicont: nonempty homology map extend Scalars equiv
-- statement:
--   The Semicont construction uses the nonempty homology map extend Scalars equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L437-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L437-L445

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

theorem GlobalTheory.Semicont.nonempty_homology_map_extendScalars_equiv {R : Type u₁} (A : Type u₂) [CommRing R]
    [CommRing A] [inst : Algebra R A] (S : ShortComplex (ModuleCat.{v} R)) :
    Nonempty ((S.map (ModuleCat.extendScalars (algebraMap R A))).homology ≃ₗ[A]
      (LinearMap.ker (S.g.hom.baseChange A) ⧸
        (LinearMap.range (S.f.hom.baseChange A)).submoduleOf
          (LinearMap.ker (S.g.hom.baseChange A)))) := by sorry
