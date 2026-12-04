-- Prove2me | Theorems.hex_8c.hex_c0.Thm_GlobalTheory_TorsionBoundCompare_sub_mem_of_gen
-- name    : GlobalTheory.TorsionBoundCompare.sub_mem_of_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:41:19.153029+00:00
-- url     : https://prove2.me/theorems/8cc04be9-c329-5bba-a80c-e7ad7a84743d
-- title:
--   Torsion Bound Compare: sub mem of gen
-- statement:
--   The Torsion Bound Compare construction uses the sub mem of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L103-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L103-L128

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {Z O R M J ι : Type} [CommRing Z] [CommRing O] [CommRing R] [Algebra Z O] [Algebra Z R]
  [AddCommGroup M] [Module O M] [Fintype J] [Fintype ι] (o : Module.Basis J Z O) {r : ℕ}
  (e : Fin r ≃ ι × J)

theorem GlobalTheory.TorsionBoundCompare.sub_mem_of_gen (A : Subring R) (π : R) (σ : R → R)
    (T : (O ⊗[Z] R) ⊗[O] M →ₗ[O] (O ⊗[Z] R) ⊗[O] M)
    (hT : ∀ (a : R) y, T (((1 : O) ⊗ₜ[Z] a : O ⊗[Z] R) • y) = ((1 : O) ⊗ₜ[Z] σ a : O ⊗[Z] R) • T y)
    (hσ : ∀ a ∈ A, σ a ∈ A ∧ ∃ b ∈ A, σ a - a = π * b) (n : Fin r → (O ⊗[Z] R) ⊗[O] M)
    (hn : ∀ k, ∃ a, (∀ j, a j ∈ A) ∧ T (n k) - n k = ((1 : O) ⊗ₜ[Z] π : O ⊗[Z] R) • cmb n a)
    (a : Fin r → R) (ha : ∀ j, a j ∈ A) :
    ∃ b, (∀ j, b j ∈ A) ∧ T (cmb n a) - cmb n a = ((1 : O) ⊗ₜ[Z] π : O ⊗[Z] R) • cmb n b := by sorry
