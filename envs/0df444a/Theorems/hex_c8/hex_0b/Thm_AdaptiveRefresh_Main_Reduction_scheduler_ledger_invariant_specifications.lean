-- Prove2me | Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_ledger_invariant_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T07:51:31.216315+00:00
-- url     : https://prove2.me/theorems/c80b8725-1809-57fc-a3b1-d9b8f3373370
-- title:
--   Preservation and use of the packed ledger invariant
-- statement:
--   Packed row edits preserve separate memory banks. The ownership invariant identifies the visible output with an enumeration of live entries and supplies the conditions for safely appending or erasing a row. Empty banks establish the invariant, and the visible graph is a permutation of the contracted child outputs.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_ledger_invariant_specifications :
  (∀ {s t : ArithmeticState} {height : ℕ}
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    PackedLedgerFrame s t height) ∧
  (∀ {s t u : ArithmeticState} {old new : ℕ}
    (first : PackedLedgerFrame s t old) (next : PackedLedgerFrame t u new)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56),
    PackedLedgerFrame s u (max old new)) ∧
  (∀ {s t : ArithmeticState} {old new : ℕ}
    (frame : PackedLedgerFrame s t old) (h : old ≤ new),
    PackedLedgerFrame s t new) ∧
  (∀ {s t : ArithmeticState} {position : ℕ}
    (ready : SchedulerEraseRow s position)
    (physical : let p := s.nr 44
      let d := s.nr 41
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let tail := s.nm (owner (s.nm 0))
      let next := s.nm (p+d)
      let prev := s.nm (p+d+d)
      let positions := Function.update (Function.update (Function.update s.nm (owner (position+1)) tail)
        tail (position+1)) p 0
      let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
      ∀ a, 3*s.nm 0 < a → t.nm a = writes a ∧ t.rm a = s.rm a),
    PackedLedgerFrame s t (s.nm 0)) ∧
  (∀ {s t : ArithmeticState}
    (room : 3*(s.nm 0+1) < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (head : LedgerNode (s.nr 2) (s.nr 56) (s.nr 45))
    (neighbor : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)))
    (physical : let p := s.nr 44
      let h := s.nr 45
      let d := s.nr 41
      let neighbor := s.nm (h+d)
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
      let linked := Function.update (Function.update (Function.update (Function.update
        indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
      ∀ a, 3*(s.nm 0+1) < a → t.nm a = linked a ∧ t.rm a = s.rm a),
    PackedLedgerFrame s t (s.nm 0+1)) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59),
    SchedulerLedgerContents t row nodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (bank : ∀ i, (i % 8 = 1 ∨ i % 8 = 3) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i),
    SchedulerLedgerContents t row nodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes) (frame : ChildRunFrame s t)
    (active : 0 < s.nr 1) (room : 3*s.nm 0 < s.nr 56),
    SchedulerLedgerContents t row nodes) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (position slot index : ℕ) (inside : position < s.nm 0) (fits : slot < 2^s.nr 2)
    (owner : s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (position+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0),
    (readOutput s)[position]? = row slot index) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (keys : List (ℕ × ℕ)) (unique : keys.Nodup)
    (covers : ∀ k : ℕ × ℕ, k ∈ keys ↔ k.1 < 2^s.nr 2 ∧ (row k.1 k.2).isSome = true),
    (readOutput s).Perm (keys.filterMap fun k => row k.1 k.2)) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slots height : ℕ) (bounded : ∀ slot i, (row slot i).isSome = true → slot < slots ∧ i < height),
    s.nm 0 ≤ slots*height) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (fits : slot < 2^s.nr 2)
    (present : (row slot index).isSome = true)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (room : 3*s.nm 0 < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2),
    ∃ position, SchedulerEraseRow s position) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (fits : slot < 2^s.nr 2)
    (vacant : row slot index = none)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (headAt : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0)
    (stride : s.nr 41 = 8*2^s.nr 2),
    LedgerNode (s.nr 2) (s.nr 56) (s.nr 44) ∧ LedgerNode (s.nr 2) (s.nr 56) (s.nr 45) ∧
      LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)) ∧ s.nm (s.nr 44) = 0) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (ledgerSlots rowCap : ℕ) (slots : s.nr 59 ≤ ledgerSlots)
    (rows : ∀ b ∈ batches, (readOutput (live.paused b.start.key).machine).length ≤ rowCap),
    ∀ ctx i, (live.rows ctx i).isSome = true → ctx < ledgerSlots ∧ i < rowCap) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (b : PieceBatch) (member : b ∈ batches),
    (live.nodes (live.slot b.start.key)).length =
      (contractPiece b.checkpoint (readOutput (live.paused b.start.key).machine)).length) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s),
    (readOutput s).Perm
      (batches.flatMap fun b => contractPiece b.checkpoint (readOutput (live.paused b.start.key).machine))) ∧
  (∀ (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (count : s.nm 0 = 0)
    (bank : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.nm (s.nr 56) (s.nr 2) 0 i = 0)
    (next : s.nr 59 = 2) (fits : 2 ≤ 2^s.nr 2),
    Nonempty (SchedulerLiveLedger regs [] s)) ∧
  (∀ (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (empty : SchedulerEmptyLedger s) (next : s.nr 59 = 2) (fits : 2 ≤ 2^s.nr 2),
    Nonempty (SchedulerLiveLedger regs [] s)) := by sorry

end AdaptiveRefresh.Main.Reduction
