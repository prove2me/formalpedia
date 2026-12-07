-- Prove2me | Theorems.hex_80.hex_e1.Thm_PvsNP_DyadicCheckpointSplice_dyadic_prefix_determines_exposed_bit
-- name    : PvsNP.DyadicCheckpointSplice.dyadic_prefix_determines_exposed_bit
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T11:03:46.294201+00:00
-- url     : https://prove2.me/theorems/80e1b573-314c-5622-93d3-35d282d1e6ae
-- title:
--   Dyadic prefix relations determine an exposed checkpoint bit from full-block boundaries
-- statement:
--   Fix a deterministic half-block transition and a binary tree of blocks with two half-block relations at the bottom. Every half-block relation contains the true transition on every start state. At the bottom and at every higher split, two accepted child pairs sharing a middle state give an accepted parent pair. The genuine whole-block boundary states are given. Suppose the correct exposed bit identifies the genuine middle of a selected block and the flipped bit, followed by the actual suffix, leads to a final state disallowed by the root relation. To test a candidate, descend to the selected block, testing the completed left sibling whenever descending right, and then test the selected left half-block against the candidate. Prove that precisely the correct bit passes.
-- source:
--   Dyadic relational composition following Hoare logic and a forced checkpoint argument adapted to binary interval proofs.

import Mathlib

set_option autoImplicit false

theorem PvsNP.DyadicCheckpointSplice.dyadic_prefix_determines_exposed_bit {S : Type} (half : S → S)
    (left right : ℕ → S → S → Prop) (block : ℕ → ℕ → S → S → Prop)
    (genuineLeft : ∀ i x, left i x (half x))
    (genuineRight : ∀ i x, right i x (half x))
    (joinHalf : ∀ i x y z, left i x y → right i y z → block 0 i x z)
    (joinBlock : ∀ d i x y z,
      block d i x y → block d (i+2^d) y z → block (d+1) i x z)
    (seed : S) (boundary : ℕ → S)
    (known : ∀ i, boundary i = ((fun x => half (half x))^[i]) seed)
    (depth query : ℕ) (before : query < 2^depth)
    (candidate : Bool → S) (answer : Bool)
    (genuine : candidate answer = half (boundary query))
    (good : S → Prop)
    (complete : ∀ z, block depth 0 seed z → good z)
    (wrong : ¬good (((fun x => half (half x))^[2^depth-(query+1)]) (half (candidate (!answer)))))
    (bit : Bool) :
    let check : ℕ → ℕ → Prop := Nat.rec (fun first => left first (boundary first) (candidate bit))
      (fun d prior first =>
        if query < first+2^d then prior first
        else block d first (boundary first) (boundary (first+2^d)) ∧ prior (first+2^d))
    check depth 0 ↔ bit = answer := by sorry
