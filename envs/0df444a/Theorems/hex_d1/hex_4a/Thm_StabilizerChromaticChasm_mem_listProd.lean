-- Prove2me | Theorems.hex_d1.hex_4a.Thm_StabilizerChromaticChasm_mem_listProd
-- name    : StabilizerChromaticChasm.mem_listProd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:45:26.649575+00:00
-- url     : https://prove2.me/theorems/d14a0595-a485-54da-b1b1-4fd7f1ff886f
-- title:
--   Mem list Prod (ARR-2026-2JKT82BDKE9W7RZK)
-- statement:
--   Formalized theorem `StabilizerChromaticChasm.mem_listProd` from **The Stabilizer and Hypergraph-State Chromatic Chasm: Exact Quantum-Classical Coloring Phase Transitions Across Qubit Graph States, Complex Flat Stabilizers, and Odd-Prime Reed-Muller Hierarchies** (`ARR-2026-2JKT82BDKE9W7RZK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StabilizerChromaticChasm.lean` (`ARR-2026-2JKT82BDKE9W7RZK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Stabilizer and Hypergraph-State Chromatic Chasm: Exact Quantum-Classical Coloring Phase Transitions Across Qubit Graph States, Complex Flat Stabilizers, and", AIRR.SCIENCE record ARR-2026-2JKT82BDKE9W7RZK, https://airr.science/papers/ARR-2026-2JKT82BDKE9W7RZK/ â€” lean/StabilizerChromaticChasm.lean#L100-L103

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem StabilizerChromaticChasm.mem_listProd {α β : Type} {A : List α} {B : List β} {a : α} {b : β}
    (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ listProd A B := by sorry
