-- Prove2me | Theorems.hex_c9.hex_92.Thm_GlobalTheory_LoopV_Cov_roots_trans
-- name    : GlobalTheory.LoopV.Cov.roots_trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:39:49.534127+00:00
-- url     : https://prove2.me/theorems/c9923290-550a-5fa5-93a6-71a4af54436f
-- title:
--   Cov: roots trans
-- statement:
--   The Cov construction uses the roots trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeCongruenceStabiliser.lean#L170-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeCongruenceStabiliser.lean#L170-L190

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

theorem GlobalTheory.LoopV.Cov.roots_trans {K : Type} [Field K] {N : ℕ} {w : Matrix (Fin N) (Fin N) K}
    (R : Finset (Fin N × Fin N)) (hw : w.det ≠ 0)
    (h : ∀ x, x ∈ lieU w ↔ ∀ i j, (i, j) ∉ R → x i j = 0) (a b c : Fin N)
    (hab : (a, b) ∈ R) (hbc : (b, c) ∈ R) : (a, c) ∈ R := by sorry
