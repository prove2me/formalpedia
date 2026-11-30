-- Prove2me | Theorems.hex_6c.hex_67.Thm_GlobalTheory_TateDecomp_norm_le_of_close
-- name    : GlobalTheory.TateDecomp.norm_le_of_close
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:02:50.376864+00:00
-- url     : https://prove2.me/theorems/6c6798f4-c092-4bc2-a538-da7bb418c411
-- title:
--   Tate Decomp: norm le of close
-- statement:
--   The Tate Decomp construction uses the norm le of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDecompositionCompletedCyclotomicIntegers.lean#L322-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDecompositionCompletedCyclotomicIntegers.lean#L322-L342

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersEqSumZetaPowStatement
import Definitions.hex_b0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDecompositionCompletedCyclotomicIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.TateDecomp
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TateDecomp.norm_le_of_close (K : FinExt l) {j : ℕ} (hj : 1 ≤ j) {y x : PadicComplex l}
    (hy : y ∈ subC (Ks K j)) (hx : x ∈ Xsum K j) (m : ℕ)
    (h : ‖y - x‖ ≤ ‖(l : PadicComplex l)‖ ^ m) : ‖y‖ ≤ ‖(l : PadicComplex l)‖ ^ m := by sorry
