-- Prove2me | Theorems.hex_8b.hex_0b.Thm_GlobalTheory_closedSub_flat_of_quotient_flat
-- name    : GlobalTheory.closedSub_flat_of_quotient_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:33.333649+00:00
-- url     : https://prove2.me/theorems/8b0bd1e0-88a1-4da3-99e5-907688c5903d
-- title:
--   Global Theory: closed Sub flat of quotient flat
-- statement:
--   The Global Theory construction uses the closed Sub flat of quotient flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSubschemeOfQuotientFlatAffine.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSubschemeOfQuotientFlatAffine.lean#L6-L25

import Mathlib
import Definitions.hex_ad.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSubschemeOfQuotientFlatAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory

theorem GlobalTheory.closedSub_flat_of_quotient_flat : ∀ (V : Type) [CommRing V] (X : Scheme.{0}) [IsAffine X] (p : X ⟶ Spec (CommRingCat.of V)) (J : X.IdealSheafData), ((Ideal.Quotient.mk (J.ideal ⟨⊤, isAffineOpen_top X⟩)).comp (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom)).Flat → Flat (J.subschemeι ≫ p) := by sorry
