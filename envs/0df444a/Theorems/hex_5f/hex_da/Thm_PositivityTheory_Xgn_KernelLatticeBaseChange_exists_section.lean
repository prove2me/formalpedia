-- Prove2me | Theorems.hex_5f.hex_da.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_exists_section
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.exists_section
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:16.806026+00:00
-- url     : https://prove2.me/theorems/5fda3958-1cb9-52de-b19c-67c9d620641f
-- title:
--   Kernel Lattice Base Change: exists section
-- statement:
--   The Kernel Lattice Base Change construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L39-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L39-L59

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.exists_section {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
    {V Z : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Z] [Module Ω Z]
    (Δ : AddSubgroup (V × Z)) (M : AddSubgroup V) (U : Submodule Ω V) (N : ℕ)
    (hΔ : ∀ a ∈ R, ∀ v ∈ Δ, a • v ∈ Δ) (hM : LocFree R N M) (hU : Summand M U)
    (hs : ∀ g ∈ M, g ∈ U → ∃ m, (g, m) ∈ Δ) :
    ∃ σ : V →ₗ[Ω] Z, ∀ v ∈ M, v ∈ U → (v, σ v) ∈ Δ := by sorry
