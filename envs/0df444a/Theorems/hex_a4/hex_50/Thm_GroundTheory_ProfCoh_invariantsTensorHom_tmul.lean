-- Prove2me | Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
-- name    : GroundTheory.ProfCoh.invariantsTensorHom_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:57.087296+00:00
-- url     : https://prove2.me/theorems/a4507c4b-c359-5d59-b39f-efe5bb8db89d
-- title:
--   Prof Coh: invariants Tensor Hom tmul
-- statement:
--   The Prof Coh construction uses the invariants Tensor Hom tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean#L167-L170

import Mathlib
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable (A B : Rep.{u} k G) (N : Subgroup G) [N.Normal]
omit [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.invariantsTensorHom_tmul (a : A.quotientToInvariants N) (b : B.quotientToInvariants N) :
    ((invariantsTensorHom A B N).hom (a ⊗ₜ[k] b) : (A ⊗ B : Rep k G)) =
      ((a : A) ⊗ₜ[k] (b : B) : (A ⊗ B : Rep k G)) := by sorry

attribute [defeq] GroundTheory.ProfCoh.invariantsTensorHom_tmul
