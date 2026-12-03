-- Prove2me | Theorems.hex_50.hex_04.Thm_APFPaper1_Source_Foundation_bill_le_of_drawsExactly
-- name    : APFPaper1.Source.Foundation.bill_le_of_drawsExactly
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T23:50:11.581764+00:00
-- url     : https://prove2.me/theorems/5004bde7-cee0-4f6a-821f-be1245070d70
-- title:
--   An exact drawer has a minimum bill for its family
-- statement:
--   Fix a finite family in one context. A protocol draws it exactly when it serves every member and draws no tested distinction outside the family. Suppose that for every record a protocol keeps, it serves a nonempty family of tested distinctions for which every server must keep that record. Suppose each protocol’s calibrated whole bill is the same nonnegative unit price times its number of distinct kept records. Then the exact drawer’s bill is at most that of every protocol serving the original family. Under the original B06 clauses this applies to the occupied protocol on its entire carried family and to each part’s own exact drawer.
-- source:
--   ['Theorems.Thm_APFPaper1_the_other_inputs_against_the_one_item:175; USB pullbacks v58 batch B; SHA-256 546a6efb0f5ba24ca41b2ee54fc27ec8bc384f3dced83306334a76224e7cf1fb']

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
set_option autoImplicit false
universe apfNative_u_1 apfNative_u_2 apfNative_u_3 apfNative_u_4
open APFOccupantScore.APFPaper5.K1

theorem APFPaper1.Source.Foundation.bill_le_of_drawsExactly :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {R : Type apfNative_u_3} {Record : Type apfNative_u_4}
  (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set.{apfNative_u_4} Record)
  (sufficient : P → Set.{apfNative_u_4} Record → D → Prop) (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop)
  (tested : D → Prop) (kept : P → Finset.{apfNative_u_4} Record) (eps : Real)
  (hdrawn :
    ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S)
  (hbill :
    (∀ p : P, maintained p = (↑(kept p) : Set Record)) ∧
    ∀ p : P, (calibration (wholeResource p) : ℝ) = eps * ((kept p).card : ℝ))
  (heps : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) eps)
  (p q : P) (S : Finset.{apfNative_u_1} D)
  (hp :
    @APFOccupantScore.APFPaper1.Source.DrawsExactly.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize tested p S)
  (hq :
    @APFOccupantScore.APFPaper5.K1.SourceServes.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize q S),
  @LE.le.{0} Real Real.instLE (NNReal.toReal (calibration (wholeResource p)))
    (NNReal.toReal (calibration (wholeResource q))) := by sorry
