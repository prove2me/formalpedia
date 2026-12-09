-- Prove2me | Theorems.hex_73.hex_2b.Thm_PPSLattice_lweHardFor_of_paired_dimensions
-- name    : PPSLattice.lweHardFor_of_paired_dimensions
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:15:48.424265+00:00
-- url     : https://prove2.me/theorems/732bf9f8-675e-59a1-a852-66860884e535
-- title:
--   Ordinary LWE hardness implies adaptive LWE hardness at paired dimensions
-- statement:
--   Suppose the parameters of the adaptive experiment inherit the modulus and error width of an ordinary hard LWE family, and the LWE dimension is a fixed power of the paired security parameter and recipient-count bit width. Then ordinary LWE hardness implies the adaptive chosen-recipient-count LWE hardness assumption.
-- source:
--   The ordinary and adaptive experiments of the PPSLattice formalization of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Mathlib
import Mathlib.Data.Nat.Pairing
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Definitions.hex_5a.hex_3c.Def_PPSLattice_LWEHardFor

theorem PPSLattice.lweHardFor_of_paired_dimensions (q χ : ℕ → ℕ) (P : PPSLattice.Params) (a : ℕ)
    (hn : ∀ lam N, 1 ≤ N → P.n lam N = (Nat.pair lam (Nat.clog 2 N)+2)^(2^a))
    (hq : ∀ lam N, 1 ≤ N → P.q lam N = q (P.n lam N))
    (hχ : ∀ lam N, 1 ≤ N → P.chi lam N = χ (P.n lam N))
    (hPrime : ∀ n, (q n).Prime)
    (hqCode : PPSLattice.PolyTimeOn QAlgorithms.Complexity.encNat (fun n => PPSLattice.encBin (q n)))
    (hLWE : PPSLattice.LWEHard q χ) : PPSLattice.LWEHardFor P := by sorry
