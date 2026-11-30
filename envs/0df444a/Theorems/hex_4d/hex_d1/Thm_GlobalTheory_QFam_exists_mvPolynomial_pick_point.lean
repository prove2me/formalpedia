-- Prove2me | Theorems.hex_4d.hex_d1.Thm_GlobalTheory_QFam_exists_mvPolynomial_pick_point
-- name    : GlobalTheory.QFam.exists_mvPolynomial_pick_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T18:59:45.675052+00:00
-- url     : https://prove2.me/theorems/4dd1b107-a36f-4ce9-9327-569bc6d211cc
-- title:
--   QFam: exists mv Polynomial pick point
-- statement:
--   The QFam construction uses the exists mv Polynomial pick point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMvPolynomialPickPoint.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMvPolynomialPickPoint.lean#L8-L30

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMvPolynomialPickPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open GlobalTheory GlobalTheory.QFam

theorem GlobalTheory.QFam.exists_mvPolynomial_pick_point :
    ∀ (S : Type) (T : Finset (S → ℂ)) (p : S → ℂ), ∃ Q : MvPolynomial S ℂ,
      MvPolynomial.eval p Q = 1 ∧ ∀ t ∈ T, t ≠ p → MvPolynomial.eval t Q = 0 := by sorry
