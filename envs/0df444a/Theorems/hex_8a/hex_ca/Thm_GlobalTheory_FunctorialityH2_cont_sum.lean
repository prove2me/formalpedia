-- Prove2me | Theorems.hex_8a.hex_ca.Thm_GlobalTheory_FunctorialityH2_cont_sum
-- name    : GlobalTheory.FunctorialityH2.cont_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:58:14.46873+00:00
-- url     : https://prove2.me/theorems/8aca8098-7be4-5bc1-a3e7-72b012158e0e
-- title:
--   Functoriality H2: cont sum
-- statement:
--   The Functoriality H2 construction uses the cont sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean#L160-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean#L160-L165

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

theorem GlobalTheory.FunctorialityH2.cont_sum {ι M M' : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [AddCommGroup M'] [Module O M'] [TopologicalSpace M'] [IsTopologicalAddGroup M']
    (s : Finset ι) (u : ι → M →ₗ[O] M') (hu : ∀ j, Continuous (u j)) :
    Continuous ((∑ j ∈ s, u j : M →ₗ[O] M') : M → M') := by sorry
