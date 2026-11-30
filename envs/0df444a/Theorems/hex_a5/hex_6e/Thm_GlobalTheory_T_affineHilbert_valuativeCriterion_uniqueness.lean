-- Prove2me | Theorems.hex_a5.hex_6e.Thm_GlobalTheory_T_affineHilbert_valuativeCriterion_uniqueness
-- name    : GlobalTheory.T.affineHilbert_valuativeCriterion_uniqueness
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:13:42.530215+00:00
-- url     : https://prove2.me/theorems/a56e4bf4-bd03-5df6-89d8-4fae1e7162bc
-- title:
--   T: affine Hilbert valuative Criterion uniqueness
-- statement:
--   The T construction uses the affine Hilbert valuative Criterion uniqueness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertValuativeCriterionUniquenessStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertValuativeCriterionUniquenessStatement.lean#L7-L8

import Mathlib
import Definitions.hex_97.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertValuativeCriterionUniqueness
import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_72.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertValuativeCriterionUniquenessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affineHilbert_valuativeCriterion_uniqueness : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B] (r : ℕ) (H : Scheme.{0}) (R : (GlobalTheory.HilbAff.functor A B r).RepresentableBy H), ValuativeCriterion.Uniqueness (R.homEquiv (𝟙 H)).1 := by sorry
