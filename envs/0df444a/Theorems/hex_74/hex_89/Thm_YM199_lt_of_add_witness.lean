-- Prove2me | Theorems.hex_74.hex_89.Thm_YM199_lt_of_add_witness
-- name    : YM199.lt_of_add_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:20:32.314141+00:00
-- url     : https://prove2.me/theorems/7489b827-6280-5721-93ba-b5530d0b0f04
-- title:
--   Lt of add witness (ARR-2026-324VWVK95S817V8D)
-- statement:
--   Formalized theorem `YM199.lt_of_add_witness` from **Second-Order Cumulant-Taylor Branch-and-Bound, Co-Rotating Gauge-B Pullback, and Zero-Seed W_v16 Mass Gaps up to beta = 143/250 for Four-Dimensional D_4 SU(3) Wilson Lattice Yang-Mills Theory** (`ARR-2026-324VWVK95S817V8D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-324VWVK95S817V8D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Second-Order Cumulant-Taylor Branch-and-Bound, Co-Rotating Gauge-B Pullback, and Zero-Seed W_v16 Mass Gaps up to beta = 143/250 for Four-Dimensional D_4 SU(3) W", AIRR.SCIENCE record ARR-2026-324VWVK95S817V8D, https://airr.science/papers/ARR-2026-324VWVK95S817V8D/ â€” src/lean/Core.lean#L19-L20

theorem YM199.lt_of_add_witness {a b : Nat} (k : Nat) (h : Nat.succ a + k = b) : a < b := by sorry
