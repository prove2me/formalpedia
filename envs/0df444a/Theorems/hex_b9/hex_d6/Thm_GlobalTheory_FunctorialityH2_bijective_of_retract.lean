-- Prove2me | Theorems.hex_b9.hex_d6.Thm_GlobalTheory_FunctorialityH2_bijective_of_retract
-- name    : GlobalTheory.FunctorialityH2.bijective_of_retract
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:16:06.89495+00:00
-- url     : https://prove2.me/theorems/b9d69919-d8a4-4544-95e5-4b9e8741f18b
-- title:
--   Functoriality H2: bijective of retract
-- statement:
--   The Functoriality H2 construction uses the bijective of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean#L167-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean#L167-L225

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
variable {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ) (z : H2 (twist ε O))

theorem GlobalTheory.FunctorialityH2.bijective_of_retract (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [ContinuousSMul O M]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (N : ι → Type) [∀ j, AddCommGroup (N j)] [∀ j, Module O (N j)] [∀ j, TopologicalSpace (N j)]
    [∀ j, IsTopologicalAddGroup (N j)] [∀ j, ContinuousConstSMul O (N j)]
    [∀ j, ContinuousSMul O (N j)]
    (N' : κ → Type) [∀ i, AddCommGroup (N' i)] [∀ i, Module O (N' i)] [∀ i, TopologicalSpace (N' i)]
    [∀ i, IsTopologicalAddGroup (N' i)] [∀ i, ContinuousConstSMul O (N' i)]
    [∀ i, ContinuousSMul O (N' i)]
    (p : ∀ j, M →ₗ[O] N j) (s : ∀ j, N j →ₗ[O] M) (p' : ∀ i, M →ₗ[O] N' i)
    (s' : ∀ i, N' i →ₗ[O] M) (hp : ∀ j, Continuous (p j)) (hs : ∀ j, Continuous (s j))
    (hp' : ∀ i, Continuous (p' i)) (hs' : ∀ i, Continuous (s' i))
    (hid : ∀ m, ∑ j, s j (p j m) + ∑ i, s' i (p' i m) = m)
    (hN : ∀ j, Function.Bijective (phi ε z (N j)))
    (hN' : ∀ i, Function.Bijective (phi ε z (N' i))) :
    Function.Bijective (phi ε z M) := by sorry
