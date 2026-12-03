-- Prove2me | Theorems.hex_8d.hex_ff.Thm_GlobalTheory_PicLoc_exists_etale_faithfullyFlat_mapAlgebra_eq_one
-- name    : GlobalTheory.PicLoc.exists_etale_faithfullyFlat_mapAlgebra_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:46:00.961146+00:00
-- url     : https://prove2.me/theorems/8dff8922-0fb0-563c-9bd2-5b85b221b292
-- title:
--   Pic Loc: exists etale faithfully Flat map Algebra eq one
-- statement:
--   The Pic Loc construction uses the exists etale faithfully Flat map Algebra eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleFaithfullyFlatPicMapAlgebraEqOne.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleFaithfullyFlatPicMapAlgebraEqOne.lean#L21-L54

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicPiIsOfFinOrder
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatPicMapAlgebraEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.PicLoc

theorem GlobalTheory.PicLoc.exists_etale_faithfullyFlat_mapAlgebra_eq_one : ∀ (A : Type) [CommRing A] (c : CommRing.Pic A), ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (_ : Module.FaithfullyFlat A B), CommRing.Pic.mapAlgebra A B c = 1 := by sorry
