-- Prove2me | Theorems.hex_95.hex_58.Thm_UpperTheory_Cb_OffDiagonalContinuation_cont_iff
-- name    : UpperTheory.Cb.OffDiagonalContinuation.cont_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:21.017456+00:00
-- url     : https://prove2.me/theorems/9558aea7-4b7b-545a-a902-11d7b1da80df
-- title:
--   Off Diagonal Continuation: cont iff
-- statement:
--   The Off Diagonal Continuation construction uses the cont iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/OffDiagonalContinuationInductive.lean#L353-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/OffDiagonalContinuationInductive.lean#L353-L367

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
open UpperTheory UpperTheory.Cb UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))

theorem UpperTheory.Cb.OffDiagonalContinuation.cont_iff (q : ℕ) (i m : ℤ) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (K : Ideal A) :
    HtOffCont q φ K D s t m i ↔ (sysOf φ D s t q i m he K).Surj ∧ (sysOf φ D s t q i m he K).Inj := by sorry
