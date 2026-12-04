-- Prove2me | Theorems.hex_9d.hex_dc.Thm_UpperTheory_quotient_frame_from_permutation
-- name    : UpperTheory.quotient_frame_from_permutation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:17.758507+00:00
-- url     : https://prove2.me/theorems/9ddc36bc-6d21-543e-965b-88d3850e56b1
-- title:
--   Upper Theory: quotient frame from permutation
-- statement:
--   The Upper Theory construction uses the quotient frame from permutation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/QuotientFrameFromPermutation.lean#L30-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/QuotientFrameFromPermutation.lean#L30-L59

import Mathlib
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_09.hex_06.Def_Development_AutomorphicArithmetic_DivisorFrames_QuotientFrameFromPermutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)

theorem UpperTheory.quotient_frame_from_permutation :
    ∀ (X : Scheme.{0}) (E Q : X.Modules) (p : E ⟶ Q) (m r : ℕ) (U : X.Opens) (e : Fin m ⊕ Fin r → Γ(E, U)) (x : X),
        Epi p → IsFrame e → IsVB Q r → x ∈ U →
        ∃ (σ : Equiv.Perm (Fin m ⊕ Fin r)) (W : X.Opens) (hW : W ≤ U), x ∈ W ∧
          IsFrame fun k => resM Q hW (p.app U (e (σ (Sum.inr k)))) := by sorry
