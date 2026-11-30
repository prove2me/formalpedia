-- Prove2me | Theorems.hex_65.hex_65.Thm_GlobalTheory_T_affineHilbertSections_finite_flat
-- name    : GlobalTheory.T.affineHilbertSections_finite_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:12:27.958863+00:00
-- url     : https://prove2.me/theorems/6565fb7f-057b-45e4-96a4-99a338276918
-- title:
--   T: affine Hilbert Sections finite flat
-- statement:
--   The T construction uses the affine Hilbert Sections finite flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsFiniteFlatStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsFiniteFlatStatement.lean#L6-L7

import Mathlib
import Definitions.hex_97.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsFiniteFlat
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsFiniteFlatStatement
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

theorem GlobalTheory.T.affineHilbertSections_finite_flat : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (r : ℕ) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (W : Z.affineOpens), Module.Finite Γ(Z, W) (GlobalTheory.HilbAff.Sec A B y W) ∧ Module.Flat Γ(Z, W) (GlobalTheory.HilbAff.Sec A B y W) := by sorry
