-- Prove2me | Theorems.hex_9b.hex_e7.Thm_GlobalTheory_Mem_DivInhab_mem_span_ker
-- name    : GlobalTheory.Mem.DivInhab.mem_span_ker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:36.854231+00:00
-- url     : https://prove2.me/theorems/9be72eaf-cb25-50ff-8920-fba6f0e6793d
-- title:
--   Div Inhab: mem span ker
-- statement:
--   The Div Inhab construction uses the mem span ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L59-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L59-L110

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K V M ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M] [Fintype ι]
  {σ : K →+* ℂ} (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V)

theorem GlobalTheory.Mem.DivInhab.mem_span_ker (h : LinearIndependent ℂ (fun i => e (b i))) {S : Type} [Fintype S] (T : S → M →ₗ[ℂ] M)
    (hT : ∀ v x, ∃ y, e y = T v (e x)) {φ : M} (hφ : φ ∈ Submodule.span ℂ (Set.range fun i => e (b i)))
    (h0 : ∀ v, T v φ = 0) : φ ∈ Submodule.span ℂ (e '' {x | ∀ v, T v (e x) = 0}) := by sorry
