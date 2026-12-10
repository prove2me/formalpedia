-- Prove2me | Theorems.hex_97.hex_28.Thm_HypergraphBlowupCore_kst_cherry_lower_bound_and_supersaturation
-- name    : HypergraphBlowupCore.kst_cherry_lower_bound_and_supersaturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:13:20.74578+00:00
-- url     : https://prove2.me/theorems/9728f606-0c3a-5afc-b0c5-909db15fbf11
-- title:
--   Kst cherry lower bound and supersaturation: Theorem 3 (Universal Kovari-Sos-Turan Double-Counting Cherry Lower Bound & Supersaturation):
-- statement:
--   Theorem 3 (Universal Kovari-Sos-Turan Double-Counting Cherry Lower Bound & Supersaturation):
--       For EVERY n in Nat and EVERY degree sequence d : Fin n -> Nat with total sum E = sum_i d_i:
--       (i)  Exact integer KST convexity inequality:
--              (n : Int) * sum_i (d_i * (d_i - 1)) >= E * (E - n).
--       (ii) Supersaturation corollary: for EVERY threshold t in Nat, if E >= n * t then
--              sum_i (d_i * (d_i - 1)) >= n * t * (t - 1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphBlowupCore.kst_cherry_lower_bound_and_supersaturation` from `lean/HypergraphBlowupCore.lean` (`ARR-2026-5YWR6ZMHE98PQBAM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs", AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM, https://airr.science/papers/ARR-2026-5YWR6ZMHE98PQBAM/ (DOI: 10.5281/zenodo.24650475) — lean/HypergraphBlowupCore.lean#L210-L274

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem HypergraphBlowupCore.kst_cherry_lower_bound_and_supersaturation (n : Nat) (d : Fin n → Nat) :
    let E : Int := (sumNat n d : Int)
    let cherries : Int := sumInt n (fun i => (d i : Int) * ((d i : Int) - 1))
    ((n : Int) * cherries ≥ E * (E - (n : Int))) ∧
    (∀ t : Nat, E ≥ (n : Int) * (t : Int) →
      cherries ≥ (n : Int) * (t : Int) * ((t : Int) - 1)) := by sorry
