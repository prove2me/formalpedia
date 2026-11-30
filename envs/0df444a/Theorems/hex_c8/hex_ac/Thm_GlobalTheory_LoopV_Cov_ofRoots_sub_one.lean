-- Prove2me | Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LoopV_Cov_ofRoots_sub_one
-- name    : GlobalTheory.LoopV.Cov.ofRoots_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:39:45.588133+00:00
-- url     : https://prove2.me/theorems/c8ac25c5-23a9-528c-9468-2dd50288afce
-- title:
--   Cov: of Roots sub one
-- statement:
--   The Cov construction uses the of Roots sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeCongruenceStabiliser.lean#L217-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeCongruenceStabiliser.lean#L217-L228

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

theorem GlobalTheory.LoopV.Cov.ofRoots_sub_one {K : Type} [Field K] {N : ℕ} (φ : K →+* ℂ) (R : Finset (Fin N × Fin N))
    (hR : ∀ q ∈ R, q.1 < q.2) (y : Matrix (Fin N) (Fin N) K) (hy : ∀ i j, (i, j) ∉ R → y i j = 0)
    (c : R → ℂ) (hc : ∀ q : R, c q = φ (y q.1.1 q.1.2)) : ofRoots R c - 1 = y.map φ := by sorry
