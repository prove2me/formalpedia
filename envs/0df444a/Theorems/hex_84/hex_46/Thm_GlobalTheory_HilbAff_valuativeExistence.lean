-- Prove2me | Theorems.hex_84.hex_46.Thm_GlobalTheory_HilbAff_valuativeExistence
-- name    : GlobalTheory.HilbAff.valuativeExistence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:11:26.764299+00:00
-- url     : https://prove2.me/theorems/8446752f-5909-57cd-aa75-162a589b4dbc
-- title:
--   Hilb Aff: valuative Existence
-- statement:
--   The Hilb Aff construction uses the valuative Existence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeValuativeCriterionExistence.lean#L75-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeValuativeCriterionExistence.lean#L75-L98

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataComapIdealTopOfIsAffineStatement
import Definitions.hex_48.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSubschemeOfQuotientFlatAffineStatement
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatIdealValuationRingPullbackStatement
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeValuativeCriterionExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.valuativeExistence (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B]
    [Module.Finite A B] (r : ℕ) (H : Scheme.{0}) (R : (GlobalTheory.HilbAff.functor A B r).RepresentableBy H) :
    ValuativeCriterion.Existence (R.homEquiv (𝟙 H)).1 := by sorry
