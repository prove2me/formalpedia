-- Prove2me | Theorems.hex_a7.hex_ea.Thm_IsingPottsLadderV4_z2_transferPow_eq_mat2Pow
-- name    : IsingPottsLadderV4.z2_transferPow_eq_mat2Pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:09.774888+00:00
-- url     : https://prove2.me/theorems/a7eaaf85-effb-5105-afb7-3dd1964f2c63
-- title:
--   Z2 transfer Pow eq mat2 Pow (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.z2_transferPow_eq_mat2Pow` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L230-L244

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.z2_transferPow_eq_mat2Pow (K : Bool → Bool → Int) (g : Bool → Int) (n : Nat) :
    let T : Mat2 := ⟨K false false, K false true, K true false, K true true⟩
    let Tn := mat2Pow T n
    transferPow [false, true] K g n false = Tn.m00 * g false + Tn.m01 * g true ∧
    transferPow [false, true] K g n true  = Tn.m10 * g false + Tn.m11 * g true := by sorry
