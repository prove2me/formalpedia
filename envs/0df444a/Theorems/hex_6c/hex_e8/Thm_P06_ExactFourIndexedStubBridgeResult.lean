-- Prove2me | Theorems.hex_6c.hex_e8.Thm_P06_ExactFourIndexedStubBridgeResult
-- name    : P06_ExactFourIndexedStubBridgeResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T13:45:04.520235+00:00
-- url     : https://prove2.me/theorems/6ce8a5df-47d7-5904-9eaa-947662819240
-- title:
--   Lossless transfer of positional old-stub pairs to indexed clauses
-- statement:
--   For any finite deficit profile and any `Fin P`-indexed schedule of in-range positional old-stub pairs, if each pair has distinct old owners and no positional endpoint is reused across pair indices or sides, then the source position-to-IndexedOldStub map is bijective and every variable's indexed stub fiber has exactly its profile multiplicity. Transferring the schedule to indexed occurrences preserves the owner of each endpoint, endpoint nonreuse, pair injectivity, and the same `Fin P` clause indices. Forgetting the local occurrence coordinates from each indexed mixed clause yields exactly the positional mixed clause, and each indexed clause is Nodup. `balanced_positional_lift` specializes this bridge to the antipodal positions, conditional on their source positional different-owner premise. Regression cases cover balanced `[1,1,1]`, non-first dominant `[1,4,1]`, and zero `[0,0]`. The position-to-index map is noncomputable, and F may be zero; no bounded fresh-variable allocation or construction-time claim is made. This is not a full formula/IPS/optimal-padding theorem; arbitrary input CNF clause identifiers are not represented by this deficit-stub model.
-- source:
--   P06 exact-four candidate, ProveStaging/execute-exact-four/ExactFourGap.lean, plus the publicly released optimal old-stub pairing theorem f7836daf-f459-579e-87f8-6b512fcfaa44.

import Definitions.hex_b5.hex_16.Def_P06_ExactFourIndexedStubBridgeModel

theorem P06_ExactFourIndexedStubBridgeResult
    {profile : List Nat} {P : Nat} (F : Nat)
    (positions : Fin P → Fin profile.sum × Fin profile.sum)
    (hDifferent : ∀ i,
      oldStubOwner profile (positions i).1.val ≠
        oldStubOwner profile (positions i).2.val)
    (hNoReuse : ∀ i j (b c : Bool),
      (if b then (positions i).2 else (positions i).1) =
        (if c then (positions j).2 else (positions j).1) →
      i = j ∧ b = c) :
    Fintype.card (IndexedOldStub profile) = profile.sum ∧
    (∀ v : Fin profile.length,
      Fintype.card {s : IndexedOldStub profile // s.1 = v} = profile.get v) ∧
    Function.Bijective (indexedOldStubAt profile) ∧
    Function.Injective (indexedPairFromPositions positions) ∧
    (∀ i,
      (indexedPairFromPositions positions i).1.1.val =
        oldStubOwner profile (positions i).1.val ∧
      (indexedPairFromPositions positions i).2.1.val =
        oldStubOwner profile (positions i).2.val) ∧
    (∀ i,
      (indexedPairFromPositions positions i).1.1.val ≠
        (indexedPairFromPositions positions i).2.1.val) ∧
    (∀ i j (b c : Bool),
      (if b then (indexedPairFromPositions positions i).2
       else (indexedPairFromPositions positions i).1) =
        (if c then (indexedPairFromPositions positions j).2
         else (indexedPairFromPositions positions j).1) →
      i = j ∧ b = c) ∧
    (∀ i,
      forgetIndexedClause
        (indexedPairClause F (indexedPairFromPositions positions i) i.val) =
      positionalPairClause profile F
        ((positions i).1.val, (positions i).2.val) i.val) ∧
    (∀ i,
      (indexedPairClause F (indexedPairFromPositions positions i) i.val).Nodup) ∧
    (indexedPairClauseFamily F positions).length = P := by sorry
