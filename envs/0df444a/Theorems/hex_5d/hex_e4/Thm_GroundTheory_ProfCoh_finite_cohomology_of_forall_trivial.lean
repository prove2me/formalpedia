-- Prove2me | Theorems.hex_5d.hex_e4.Thm_GroundTheory_ProfCoh_finite_cohomology_of_forall_trivial
-- name    : GroundTheory.ProfCoh.finite_cohomology_of_forall_trivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:28:32.297361+00:00
-- url     : https://prove2.me/theorems/5de4cae4-0628-5d5f-9401-48b81e1ec884
-- title:
--   Prof Coh: finite cohomology of forall trivial
-- statement:
--   The Prof Coh construction uses the finite cohomology of forall trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean#L123-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean#L123-L179

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_a7.hex_8a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Devissage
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
open CategoryTheory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.finite_cohomology_of_forall_trivial [CompactSpace G] (n R : ℕ) (W₀ : OpenSubgroup G)
    (h : ∀ V : OpenSubgroup G, V ≤ W₀ → ∀ (A : Rep.{u} (ULift.{u} ℤ) (V : Subgroup G))
      [IsDiscreteRep A] [Finite A], (∀ (g : (V : Subgroup G)) (a : A), A.ρ g a = a) →
        (∀ a : A, n • a = 0) → ∀ r ≤ R, Finite (cohomology A r))
    (U : OpenSubgroup G) (M : Rep.{u} (ULift.{u} ℤ) (U : Subgroup G)) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) : ∀ r ≤ R, Finite (cohomology M r) := by sorry
