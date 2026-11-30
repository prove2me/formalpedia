-- Prove2me | Theorems.hex_5d.hex_12.Thm_PvsNP_MonotonePhaseRecords_exists_payload_avoiding_small_records
-- name    : PvsNP.MonotonePhaseRecords.exists_payload_avoiding_small_records
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T08:44:00.681668+00:00
-- url     : https://prove2.me/theorems/5d12594d-615a-485a-8fd8-42b91ab143a0
-- title:
--   One Boolean payload avoids many small selective record classes
-- statement:
--   For finitely many windows, give a finite record function on Boolean payloads, an eligibility condition, and a set of coordinates determined by each record. On every eligible record class the inputs agree on its selected coordinates, and the class selects at least u coordinates. If the number of windows times the maximum number of records per window times two to the number of remaining coordinates is less than the size of the Boolean cube, some single payload is ineligible at all windows.
-- source:
--   Multiscale live-input replay for near-saturated exact MCSP.

import Mathlib

set_option autoImplicit false

theorem PvsNP.MonotonePhaseRecords.exists_payload_avoiding_small_records {Bit Window : Type}
    [Fintype Bit] [DecidableEq Bit] [Fintype Window]
    {Record : Window → Type} [∀ w, Fintype (Record w)]
    (eligible : Window → (Bit → Bool) → Prop)
    (record : ∀ w, (Bit → Bool) → Record w)
    (owned : ∀ w, Record w → Finset Bit) (u capacity : ℕ)
    (enough : ∀ w x, eligible w x → u ≤ (owned w (record w x)).card)
    (agrees : ∀ w x y, eligible w x → eligible w y → record w x = record w y →
      ∀ i ∈ owned w (record w x), x i = y i)
    (bounded : ∀ window, Fintype.card (Record window) ≤ capacity)
    (large : Fintype.card Window*capacity*2^(Fintype.card Bit-u) < 2^Fintype.card Bit) :
    ∃ input, ∀ window, ¬eligible window input := by sorry
