-- Prove2me | Theorems.hex_b6.hex_f9.Thm_GlobalTheory_HeightCounting_finrank_eq_of_mem_iff
-- name    : GlobalTheory.HeightCounting.finrank_eq_of_mem_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:20.775229+00:00
-- url     : https://prove2.me/theorems/b6f91030-064e-5f1a-bc97-7ced3f56df60
-- title:
--   Height Counting: finrank eq of mem iff
-- statement:
--   The Height Counting construction uses the finrank eq of mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L48-L53

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.HeightCounting
variable {Qp LL V B : Type} [Field Qp] [Field LL] [Algebra Qp LL] [AddCommGroup V] [Module LL V] [Module Qp V]
  [IsScalarTower Qp LL V] [AddCommGroup B] [Module Qp B]

theorem GlobalTheory.HeightCounting.finrank_eq_of_mem_iff {M : Type} [AddCommGroup M] [Module LL M] (T : M ≃ₗ[LL] M) (S S' : Submodule LL M)
    (h : ∀ x, x ∈ S ↔ T x ∈ S') : finrank LL ↥S = finrank LL ↥S' := by sorry
