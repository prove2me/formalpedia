-- Prove2me | Theorems.hex_64.hex_be.Thm_GlobalTheory_FockCompare_exists_orthogonal_basis_mem_or_mem
-- name    : GlobalTheory.FockCompare.exists_orthogonal_basis_mem_or_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:22:20.40469+00:00
-- url     : https://prove2.me/theorems/64bec957-4219-524f-9fae-39c93640dd59
-- title:
--   Fock Compare: exists orthogonal basis mem or mem
-- statement:
--   The Fock Compare construction uses the exists orthogonal basis mem or mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedBasisOrthogonal.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedBasisOrthogonal.lean#L11-L39

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockCompare

theorem GlobalTheory.FockCompare.exists_orthogonal_basis_mem_or_mem {E V : Type} [Field E] {c : E →+* E} [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (h2 : (2 : E) ≠ 0) (B : V →ₗ[E] V →ₛₗ[c] E)
    (hB : ∀ x y, c (B x y) = B y x) {P N : Submodule E V} (hc : IsCompl P N)
    (ho : ∀ x ∈ P, ∀ y ∈ N, B y x = 0) {n : ℕ} (hn : Module.finrank E V = n) :
    ∃ b : Module.Basis (Fin n) E V, (∀ i j, i ≠ j → B (b i) (b j) = 0) ∧ ∀ i, b i ∈ P ∨ b i ∈ N := by sorry
