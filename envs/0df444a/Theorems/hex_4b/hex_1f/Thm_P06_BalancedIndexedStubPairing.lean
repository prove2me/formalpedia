-- Prove2me | Theorems.hex_4b.hex_1f.Thm_P06_BalancedIndexedStubPairing
-- name    : P06_BalancedIndexedStubPairing
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:34:21.937202+00:00
-- url     : https://prove2.me/theorems/4b1f0396-19e2-5f61-95a3-623b2b8eebb7
-- title:
--   Balanced positional schedule as an indexed old-occurrence matching
-- statement:
--   Given an occurrence profile whose total is D, a maximum deficit d, and P ≤ floor(D/2), with d ≤ ceil(D/2), there is a concrete indexed pairing. First, Fin D is bijective with the sigma type of original profile indices and local occurrence slots; each position maps to its block owner and local slot, with p = block.start + slot. For each i < P, the pair is exactly the occurrences at positions i and i + ceil(D/2). The two owners in each pair differ, the pair map is injective, and equality between any two selected endpoints forces the same pair index and endpoint side. This certifies an actual no-reuse matching on original indexed occurrences, including zero-length groups and empty/zero profiles. It is a balanced matching bridge only; it does not construct or certify a complete exact-four CNF formula.
-- source:
--   Continuation of the verified old-stub pairing model; the balanced positional schedule is transported to actual original-index/local-slot occurrences.

import Definitions.hex_f8.hex_93.Def_P06_BalancedIndexedStubPairingModel

theorem P06_BalancedIndexedStubPairing
    (profile : List Nat) (D d P : Nat)
    (hD : D = profile.sum)
    (hP : P ≤ D / 2)
    (hMax : ∀ n, n ∈ profile → n ≤ d)
    (hBalanced : d ≤ (D + 1) / 2) :
    Function.Bijective (P06BalancedIndexedPairing.positionIndexedStubEquiv profile) ∧
    (∀ p, (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1.val =
      P06BalancedIndexedPairing.oldStubOwner profile p.val) ∧
    (∀ p, ∃ b : P06BalancedIndexedPairing.OldStubBlock,
      b ∈ P06BalancedIndexedPairing.oldStubBlocks profile ∧
      b.varId = (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1.val ∧
      b.size = profile.get (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1 ∧
      p.val = b.start + (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).2.val) ∧
    (∃ pair : Fin P → P06BalancedIndexedPairing.IndexedOldStub profile ×
        P06BalancedIndexedPairing.IndexedOldStub profile,
      pair = (fun i =>
        P06BalancedIndexedPairing.balancedIndexedPair profile D P hD hP i) ∧
      Function.Injective pair ∧
      (∀ i, (pair i).1.1.val ≠ (pair i).2.1.val) ∧
      (∀ i j (b c : Bool),
        (if b then (pair i).2 else (pair i).1) =
          (if c then (pair j).2 else (pair j).1) →
        i = j ∧ b = c)) := by sorry
