-- Prove2me | Theorems.hex_4a.hex_5f.Thm_GlobalTheory_T_affineHilbertChart_representable
-- name    : GlobalTheory.T.affineHilbertChart_representable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:24.002691+00:00
-- url     : https://prove2.me/theorems/4a5f5c98-fb48-5b45-9b40-84a1bd80d4cf
-- title:
--   T: affine Hilbert Chart representable
-- statement:
--   The T construction uses the affine Hilbert Chart representable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertChartRepresentableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertChartRepresentableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_86.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertChartRepresentable
import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_ca.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertChartRepresentableStatement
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

theorem GlobalTheory.T.affineHilbertChart_representable : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N), ∃ (X : Scheme.{0}) (x : (GlobalTheory.HilbAff.functor A B r).obj (op X)), IsAffine X ∧ LocallyOfFiniteType x.1 ∧ GlobalTheory.HilbAff.Basic A B e σ x ∧ ∀ (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)), GlobalTheory.HilbAff.Basic A B e σ y → ∃! g : Z ⟶ X, (GlobalTheory.HilbAff.functor A B r).map g.op x = y := by sorry
