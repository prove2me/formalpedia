-- Prove2me | Theorems.hex_9a.hex_a1.Thm_APFPaper5_K1_sourceCounted_leastBill_of_counted
-- name    : APFPaper5.K1.sourceCounted_leastBill_of_counted
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T16:31:59.33913+00:00
-- url     : https://prove2.me/theorems/9aa18ba0-83ca-4036-a0f4-9ee408c14732
-- title:
--   sourceCounted leastBill of counted
-- statement:
--   Result: sourceCounted leastBill of counted. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem sourceCounted_leastBill_of_counted (L : RecordLedger D P Record) (tested : D → Prop) (C : ℝ)
--       (dist : ι → D) (h : Counted L tested C dist) :
--       SourceCounted (leastBill L.wholeResource L.calibration L.maintained) L.wholeResource
--         L.calibration L.maintained L.sufficient L.usesToRealize tested C dist
--   ```
--
--   Module context and limits: Theorems retain the supplied support predicates, finite record type, nonnegative weights and own-record or SourceCounted hypotheses. leastBill remains an unruled candidate with empty real infimum zero. Ledger specialization is proved without asserting all source bills are additive.
--
--   Source scope parameters:
--
--   ```lean
--   variable {D P R Record : Type*}
--   variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]
--   variable [Fintype Record]
--   variable {P R Record : Type*}
--   variable {D : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D] [Fintype Record]
--   variable {D P Record : Type*}
--   variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K1_on_source_data:299; pullbacks v39; source SHA-256 6ca5d9b66c50938e503e99cb664a99b1add8b80f418492260dbb096c787f5371']

import Definitions.hex_5c.hex_39.Def_APFPaper5_K1_SourcePartyScore
import Definitions.hex_2c.hex_ff.Def_APFPaper5_K1_Counted
import Theorems.hex_98.hex_88.Thm_APFPaper5_K1_partyScore_meets_K1_of_own_record
import Theorems.hex_28.hex_a3.Thm_APFPaper5_K1_memberNeeds_subset_familyNeeds_explicit
import Theorems.hex_7e.hex_46.Thm_APFPaper5_K1_familyNeeds_eq_of_exactly_served_explicit
import Theorems.hex_e5.hex_5b.Thm_APFPaper5_K1_ledger_party_score_meets_K1_explicit
import Theorems.hex_d6.hex_76.Thm_APFPaper5_K1_ledger_counted_family_party_score_satisfies_K1_explicit
import Definitions.hex_5e.hex_bb.Def_APFPaper5_K1_counted_pair_with_relation_Vocabulary
import Theorems.hex_a9.hex_6f.Thm_APFPaper5_K1_PaidPair_b05_holds
import Theorems.hex_64.hex_89.Thm_APFPaper5_K1_PaidPair_pair_is_counted
import Theorems.hex_83.hex_c5.Thm_APFPaper5_K1_PaidPair_relation_is_joint
set_option autoImplicit false
universe apfNative_u_1 apfNative_u_2 apfNative_u_3 apfNative_u_4

theorem APFPaper5.K1.sourceCounted_leastBill_of_counted :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {Record : Type apfNative_u_3} {ι : Type apfNative_u_4}
  [inst : Fintype.{apfNative_u_4} ι] [inst_1 : DecidableEq.{apfNative_u_4 + 1} ι]
  [inst_2 : DecidableEq.{apfNative_u_1 + 1} D]
  (L : APFPaper1.RecordLedger.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record) (tested : D → Prop) (C : Real)
  (dist : ι → D)
  (h :
    @APFPaper5.K1.Counted.{apfNative_u_1, apfNative_u_2, apfNative_u_3, apfNative_u_4} D P Record ι inst inst_1 inst_2 L
      tested C dist),
  @APFPaper5.K1.SourceCounted.{apfNative_u_1, apfNative_u_2, apfNative_u_3, apfNative_u_3, apfNative_u_4} D P
    (Finset.{apfNative_u_3} Record) Record ι inst inst_1 inst_2
    (@APFPaper5.K1.leastBill.{apfNative_u_2, apfNative_u_3, apfNative_u_3} P (Finset.{apfNative_u_3} Record) Record
      (@APFPaper1.RecordLedger.wholeResource.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record L)
      (@APFPaper1.RecordLedger.calibration.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record L)
      (@APFPaper1.RecordLedger.maintained.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record L))
    (@APFPaper1.RecordLedger.wholeResource.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record L)
    (@APFPaper1.RecordLedger.calibration.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record L)
    (@APFPaper1.RecordLedger.maintained.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record L)
    (@APFPaper1.RecordLedger.sufficient.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record L)
    (@APFPaper1.RecordLedger.usesToRealize.{apfNative_u_1, apfNative_u_2, apfNative_u_3} D P Record L) tested C dist := by sorry
