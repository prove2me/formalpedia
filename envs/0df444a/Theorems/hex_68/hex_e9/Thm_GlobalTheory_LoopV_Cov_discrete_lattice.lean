-- Prove2me | Theorems.hex_68.hex_e9.Thm_GlobalTheory_LoopV_Cov_discrete_lattice
-- name    : GlobalTheory.LoopV.Cov.discrete_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:48:16.860126+00:00
-- url     : https://prove2.me/theorems/68e955ab-d336-5e23-bdcf-047f3980bbc5
-- title:
--   Cov: discrete lattice
-- statement:
--   The Cov construction uses the discrete lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeCongruenceStabiliser.lean#L230-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeCongruenceStabiliser.lean#L230-L294

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_28.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizerStatement
import Definitions.hex_6e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRootStatement
import Definitions.hex_1b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBoundStatement
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroupStatement
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cov
open MeasureTheory Pointwise

theorem GlobalTheory.LoopV.Cov.discrete_lattice {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (τ : ι → (K →+* ℂ)) (hτ : ∀ w : InfinitePlace K, ∃ v, InfinitePlace.mk (τ v) = w) {N : ℕ}
    (U : Matrix (Fin N) (Fin N) K) (hU : IsUnit U.det) (R : Finset (Fin N × Fin N))
    (hR : ∀ q ∈ R, q.1 < q.2) (J : Ideal (𝓞 K)) (Λ : Submodule ℤ (ι → R → ℂ))
    (hΛ : ∀ c ∈ Λ, ∃ x : Matrix (Fin N) (Fin N) K, (∀ i j, (i, j) ∉ R → (U * x * U⁻¹) i j = 0) ∧
      EntIn J x ∧ ∀ v (q : R), c v q = τ v ((U * x * U⁻¹) q.1.1 q.1.2)) :
    DiscreteTopology Λ := by sorry
