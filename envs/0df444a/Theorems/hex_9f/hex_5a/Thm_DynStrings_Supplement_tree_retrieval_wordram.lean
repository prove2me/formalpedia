-- Prove2me | Theorems.hex_9f.hex_5a.Thm_DynStrings_Supplement_tree_retrieval_wordram
-- name    : DynStrings.Supplement.tree_retrieval_wordram
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T22:03:36.966796+00:00
-- url     : https://prove2.me/theorems/9f5a032d-83f6-5b0a-ba34-c83551b9182e
-- title:
--   Lemma 10.1 — Word-RAM grammar retrieval
-- statement:
--   Consider a grammar held in the Word-RAM using the retrieval layout. The root of a nonempty string points to a certified grammar record, with expansion $X$ and unfolding height $d$. The word width is at least two, and the length of $X$ fits in a word.
--
--   For every coin sequence and every choice of contents for uninitialized memories, retrieval halts and produces a freshly allocated array containing exactly $X$. It preserves old blocks and does not advance the coin cursor. With an initially clean allocation frontier, the transient space throughout the operation excludes the returned array and is at most $4d$ words. For the fixed implementation, the time bound is
--   $$
--   96|X|.
--   $$
--   Retrieval of the distinguished empty handle takes at most eleven instructions and has transient space zero.
--
--   The height bound lets the caller specialize the transient-space result to the creation-round bound of the persistent parse tree.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 10.1 and Lemma 10.1. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_9e.hex_f7.Def_DynStrings_Supplement_TreeRead
import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps

open DynStrings.Supplement

theorem DynStrings.Supplement.tree_retrieval_wordram :
    (∀ {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ) (m : Mem w),
    let start : Config w := ⟨0, m.setReg 0 (.word (BitVec.ofNat w empty)), .running⟩
    let fin := run junk (treeRead empty) ω start 11
    fin.status = .halted ∧ fin.mem.regs 0 = .ptr m.next ∧
      (∃ B, fin.mem.heap m.next = some B ∧ B.size = 0 ∧ B.callerOwned = false) ∧
      ((∀ b, m.next ≤ b → m.heap b = none) → ∀ k ≤ 11,
        transientAt m.next fin.mem (run junk (treeRead empty) ω start k).mem = 0))
    ∧ (∀ {w : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (empty : ℕ)
    (m : Mem w) (root node : ℕ) (R : Block w)
    (text : List (BitVec w)) (nodes depth : ℕ) (cert : ReadableTree m node text nodes depth)
    (hfit : text.length < 2 ^ w) (hr : m.heap root = some R) (hrsize : 0 < R.size)
    (hroot : R.data 0 = .ptr node),
    ∃ ticks : ℕ,
      let fin := run junk (treeRead empty) ω ⟨0, m.setReg 0 (.ptr root), .running⟩ ticks
      ticks ≤ 96 * text.length ∧ fin.status = .halted ∧ fin.mem.regs 0 = .ptr m.next ∧
        fin.mem.coin = m.coin ∧ (∀ b < m.next, fin.mem.heap b = m.heap b) ∧
        (∃ B, fin.mem.heap m.next = some B ∧ B.size = text.length ∧ B.callerOwned = false ∧
          ∀ i (hi : i < text.length), B.data i = .word text[i]) ∧
        ((∀ b, m.next ≤ b → m.heap b = none) → ∀ k ≤ ticks,
          transientAt m.next fin.mem (run junk (treeRead empty) ω
            ⟨0, m.setReg 0 (.ptr root), .running⟩ k).mem ≤ 4 * depth)) := by sorry
