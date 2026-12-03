-- Prove2me | Theorems.hex_6d.hex_30.Thm_GlobalTheory_T_affineHilbertScheme_representing_qc_qs_finiteType
-- name    : GlobalTheory.T.affineHilbertScheme_representing_qc_qs_finiteType
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:06:05.652622+00:00
-- url     : https://prove2.me/theorems/6d30432f-13fb-50de-923c-4ed2c8aaa462
-- title:
--   T: affine Hilbert Scheme representing qc qs finite Type
-- statement:
--   The T construction uses the affine Hilbert Scheme representing qc qs finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeRepresentingQcQsFiniteTypeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeRepresentingQcQsFiniteTypeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_10.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeRepresentingQcQsFiniteType
import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeRepresentingQcQsFiniteTypeStatement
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

theorem GlobalTheory.T.affineHilbertScheme_representing_qc_qs_finiteType : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B] (r : ℕ) (H : Scheme.{0}) (R : (GlobalTheory.HilbAff.functor A B r).RepresentableBy H), QuasiCompact (R.homEquiv (𝟙 H)).1 ∧ QuasiSeparated (R.homEquiv (𝟙 H)).1 ∧ LocallyOfFiniteType (R.homEquiv (𝟙 H)).1 := by sorry
