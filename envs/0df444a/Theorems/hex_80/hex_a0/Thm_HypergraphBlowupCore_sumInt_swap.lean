-- Prove2me | Theorems.hex_80.hex_a0.Thm_HypergraphBlowupCore_sumInt_swap
-- name    : HypergraphBlowupCore.sumInt_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:12:59.938618+00:00
-- url     : https://prove2.me/theorems/80a07f9d-177d-5db7-8448-58fbea7c9f24
-- title:
--   Sum Int swap (ARR-2026-5YWR6ZMHE98PQBAM)
-- statement:
--   Formalized theorem `HypergraphBlowupCore.sumInt_swap` from **Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs** (`ARR-2026-5YWR6ZMHE98PQBAM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphBlowupCore.lean` (`ARR-2026-5YWR6ZMHE98PQBAM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs", AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM, https://airr.science/papers/ARR-2026-5YWR6ZMHE98PQBAM/ (DOI: 10.5281/zenodo.24650475) — lean/HypergraphBlowupCore.lean#L87-L97

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem HypergraphBlowupCore.sumInt_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by sorry
