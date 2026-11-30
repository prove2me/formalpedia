-- Prove2me | Theorems.hex_d7.hex_93.Thm_GlobalTheory_CompanionTheory_GelLevi_word_inner
-- name    : GlobalTheory.CompanionTheory.GelLevi.word_inner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:00:09.270699+00:00
-- url     : https://prove2.me/theorems/d793a093-6145-59a7-b1c3-63793db20170
-- title:
--   Gel Levi: word inner
-- statement:
--   The Gel Levi construction uses the word inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L110-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L110-L157

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
variable (T : ι → ι → Module.End R M) (blk : ι → ℕ) (F Z : AddSubgroup M)

theorem GlobalTheory.CompanionTheory.GelLevi.word_inner (comm : ∀ a b c d, T a b * T c d - T c d * T a b =
      (if b = c then T a d else 0) - (if d = a then T c b else 0))
    (stab : ∀ a b, ∀ x ∈ F, T a b x ∈ F)
    (pos : ∀ a b, blk a < blk b → ∀ x ∈ F, T a b x ∈ Z) {f : M} (hf : f ∈ F) (k : ℕ)
    (hk : ∀ w : List (ι × ι), w.length < k → 0 ≤ wordWt blk w → wordOp T w f ∈ Z)
    (p : List (ι × ι)) : ∀ (x : ι × ι) (t : List (ι × ι)), (∀ q ∈ p, ¬ blk q.1 < blk q.2) →
      blk x.1 < blk x.2 → (p ++ x :: t).length = k → 0 ≤ wordWt blk (p ++ x :: t) →
      wordOp T (p ++ x :: t) f ∈ Z := by sorry
