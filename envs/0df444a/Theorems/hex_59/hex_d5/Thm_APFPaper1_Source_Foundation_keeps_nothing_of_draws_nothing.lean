-- Prove2me | Theorems.hex_59.hex_d5.Thm_APFPaper1_Source_Foundation_keeps_nothing_of_draws_nothing
-- name    : APFPaper1.Source.Foundation.keeps_nothing_of_draws_nothing
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T22:03:50.547819+00:00
-- url     : https://prove2.me/theorems/59d51bf2-a572-5b40-9dff-bc2649b85b16
-- title:
--   Drawing no tested distinction leaves no kept record
-- statement:
--   Suppose every record kept by a protocol is needed by a nonempty family of tested distinctions that the protocol serves. Then a protocol drawing exactly the empty tested family keeps no records. The B06 occupant-score clauses supply the record condition on the original protocols and supply such an empty-family drawer among the parts of the occupied family. Its calibrated bill is zero by the original record price.
-- source:
--   ['Theorems.Thm_APFPaper1_the_occupant_statement_from_the_one_item:142; USB pullbacks v58 batch B; SHA-256 51a7d8406d41d45d39e247e21194df66b1ab9a81eefa98013c80aeee9388adfe']

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
set_option autoImplicit false
universe apfNative_u_1 apfNative_u_2 apfNative_u_4
open APFOccupantScore.APFPaper5.K1

theorem APFPaper1.Source.Foundation.keeps_nothing_of_draws_nothing :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {Record : Type apfNative_u_4}
  (maintained : P → Set.{apfNative_u_4} Record) (sufficient : P → Set.{apfNative_u_4} Record → D → Prop)
  (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop) (tested : D → Prop)
  (hdrawn :
    ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S)
  (q : P)
  (hq :
    @APFOccupantScore.APFPaper1.Source.DrawsExactly.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize tested q
      (@EmptyCollection.emptyCollection.{apfNative_u_1} (Finset.{apfNative_u_1} D)
        (@Finset.instEmptyCollection.{apfNative_u_1} D))),
  @Eq.{apfNative_u_4 + 1} (Set.{apfNative_u_4} Record) (maintained q)
    (@EmptyCollection.emptyCollection.{apfNative_u_4} (Set.{apfNative_u_4} Record)
      (@Set.instEmptyCollection.{apfNative_u_4} Record)) := by sorry
