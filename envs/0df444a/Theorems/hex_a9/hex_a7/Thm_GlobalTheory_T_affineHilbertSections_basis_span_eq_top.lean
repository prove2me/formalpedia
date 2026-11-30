-- Prove2me | Theorems.hex_a9.hex_a7.Thm_GlobalTheory_T_affineHilbertSections_basis_span_eq_top
-- name    : GlobalTheory.T.affineHilbertSections_basis_span_eq_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:48.383749+00:00
-- url     : https://prove2.me/theorems/a9a7a4e7-2300-5c86-a792-f20006a6e71e
-- title:
--   T: affine Hilbert Sections basis span eq top
-- statement:
--   The T construction uses the affine Hilbert Sections basis span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsBasisSpanEqTopStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsBasisSpanEqTopStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsBasisSpanEqTop
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsBasisSpanEqTopStatement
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

theorem GlobalTheory.T.affineHilbertSections_basis_span_eq_top : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (W : Z.affineOpens), Submodule.span Γ(Z, W) (Set.range fun j => GlobalTheory.HilbAff.gen A B y W (e j)) = ⊤ := by sorry
