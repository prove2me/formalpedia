-- Prove2me | Theorems.hex_76.hex_9b.Thm_PvsNP_CrossingDiagrams_ordered_emission_words_mem_P
-- name    : PvsNP.CrossingDiagrams.ordered_emission_words_mem_P
-- status  : Open
-- author  : @Jie Luo
-- created : 2026-12-06T04:45:29.409118+00:00
-- url     : https://prove2.me/theorems/769b4eda-c02a-5fef-8831-383f6ce5d943
-- title:
--   Polynomial-time comparison of emission words from least-significant-bit-first diagrams
-- statement:
--   Each input diagram is an explicit list of deterministic binary transition layers and a final list of natural-number labels. States are numbered from zero within each layer, and the start state is zero. A pair in a layer lists its successor on zero and on one. An absent transition row sends either bit to state zero, and an absent terminal label counts as zero.
--
--   A diagram with $b$ layers defines a word by taking all addresses from $0$ through $2^b-1$ in increasing numerical order. For each address, follow its $b$ bits from least to most significant. Emit nothing at terminal label zero and emit the terminal label itself otherwise. Diagrams may have different layer counts and different positions that emit nothing.
--
--   Is equality of the two resulting words decidable in deterministic time polynomial in the total binary size of the explicit tables? A proposed difference is checkable in polynomial time by counting emissions and testing two emitting addresses at the same numerical rank. A polynomial-time equality test would let a crossing certificate authenticate two adjacent seam projections without a diagram for their entire ordered matching.
-- source:
--   Least-significant-bit-first decision diagrams for chronologically ordered work-cell visits. Related verified finite equal-rank lemma https://prove2.me/theorems/78e2f5e4-f207-5e53-99e9-e2077349b4da .

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

open OAI.MetricKMedian.Binary

theorem PvsNP.CrossingDiagrams.ordered_emission_words_mem_P :
    let Table := List (List (ℕ × ℕ)) × List ℕ
    let encodeTable : Table → List Bool :=
      encodePair (encodeList (encodeList (encodePair Nat.bits Nat.bits))) (encodeList Nat.bits)
    let emissions : Table → List ℕ := fun table =>
      (List.range (2 ^ table.1.length)).filterMap fun slot =>
        let finalState := (table.1.zipIdx).foldl (fun state (layer, bit) =>
          let branch := layer.getD state (0, 0)
          if slot.testBit bit then branch.2 else branch.1) 0
        let label := table.2.getD finalState 0
        if label = 0 then none else some label
    ∃ answer : Table × Table → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (encodePair encodeTable encodeTable)
        Computability.encodeBool answer) ∧
      ∀ tables, answer tables = true ↔ emissions tables.1 = emissions tables.2 := by sorry
