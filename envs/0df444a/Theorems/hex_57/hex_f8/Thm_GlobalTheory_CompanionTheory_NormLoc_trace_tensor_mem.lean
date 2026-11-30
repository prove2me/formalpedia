-- Prove2me | Theorems.hex_57.hex_f8.Thm_GlobalTheory_CompanionTheory_NormLoc_trace_tensor_mem
-- name    : GlobalTheory.CompanionTheory.NormLoc.trace_tensor_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:23:39.233594+00:00
-- url     : https://prove2.me/theorems/57f85b83-c9ec-4c86-8858-5bfe17bd07b1
-- title:
--   Norm Loc: trace tensor mem
-- statement:
--   The Norm Loc construction uses the trace tensor mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapSecondProperty.lean#L90-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapSecondProperty.lean#L90-L107

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_2c.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapSecondProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct (includeRight)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLoc
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O']
variable {R : Type} [CommRing R] [Algebra O R]

theorem GlobalTheory.CompanionTheory.NormLoc.trace_tensor_mem (ℓ : ℕ) (τ : O' ≃ₐ[O] O') (hτ : τ ^ ℓ = 1)
    (hfix : ∀ z : O', τ z = z → z ∈ Set.range (algebraMap O O')) (t : O' ⊗[O] R) :
    ∑ j ∈ Finset.range ℓ,
        Algebra.TensorProduct.map ((τ ^ j : O' ≃ₐ[O] O').toAlgHom) (AlgHom.id O R) t ∈
      Set.range (includeRight : R →ₐ[O] O' ⊗[O] R) := by sorry
