-- Prove2me | Theorems.hex_c1.hex_24.Thm_GlobalTheory_FunctorialityH2_map_H2_sum
-- name    : GlobalTheory.FunctorialityH2.map_H2_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:58:32.415002+00:00
-- url     : https://prove2.me/theorems/c1244226-c9ee-4d3a-8e14-42aa33d05818
-- title:
--   Functoriality H2: map H2 sum
-- statement:
--   The Functoriality H2 construction uses the map H2 sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean#L63-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean#L63-L81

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

theorem GlobalTheory.FunctorialityH2.map_H2_sum {ι : Type*} (s : Finset ι) (u : ι → M →ₗ[R] M') (hu : ∀ j, Continuous (u j))
    (hue : ∀ j g m, u j (rho g m) = rho' g (u j m))
    (hs : Continuous ((∑ j ∈ s, u j : M →ₗ[R] M') : M → M'))
    (hse : ∀ g m, (∑ j ∈ s, u j) (rho g m) = rho' g ((∑ j ∈ s, u j) m)) :
    mapH2 rho rho' (∑ j ∈ s, u j) hs hse = ∑ j ∈ s, mapH2 rho rho' (u j) (hu j) (hue j) := by sorry
