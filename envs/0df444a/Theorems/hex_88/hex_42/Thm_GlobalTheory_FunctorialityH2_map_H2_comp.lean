-- Prove2me | Theorems.hex_88.hex_42.Thm_GlobalTheory_FunctorialityH2_map_H2_comp
-- name    : GlobalTheory.FunctorialityH2.map_H2_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:58:07.144068+00:00
-- url     : https://prove2.me/theorems/88426d79-f89c-4105-aec3-f46ca548fa7d
-- title:
--   Functoriality H2: map H2 comp
-- statement:
--   The Functoriality H2 construction uses the map H2 comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean#L33-L40

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.FunctorialityH2
variable {R : Type*} [CommRing R] {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable {M' : Type*} [AddCommGroup M'] [Module R M'] [TopologicalSpace M']
  [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
variable {M'' : Type*} [AddCommGroup M''] [Module R M''] [TopologicalSpace M'']
  [IsTopologicalAddGroup M''] [ContinuousConstSMul R M'']
variable (rho : Representation R G M) (rho' : Representation R G M')
  (rho'' : Representation R G M'')

theorem GlobalTheory.FunctorialityH2.map_H2_comp (u : M →ₗ[R] M') (hu : Continuous u)
    (hue : ∀ g m, u (rho g m) = rho' g (u m)) (v : M' →ₗ[R] M'') (hv : Continuous v)
    (hve : ∀ g m, v (rho' g m) = rho'' g (v m)) (hvu : Continuous (v ∘ₗ u))
    (hvue : ∀ g m, (v ∘ₗ u) (rho g m) = rho'' g ((v ∘ₗ u) m)) :
    mapH2 rho rho'' (v ∘ₗ u) hvu hvue =
      mapH2 rho' rho'' v hv hve ∘ₗ mapH2 rho rho' u hu hue := by sorry
