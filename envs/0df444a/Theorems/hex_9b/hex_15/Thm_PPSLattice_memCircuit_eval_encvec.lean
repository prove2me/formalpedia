-- Prove2me | Theorems.hex_9b.hex_15.Thm_PPSLattice_memCircuit_eval_encvec
-- name    : PPSLattice.memCircuit_eval_encvec
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:29:09.176772+00:00
-- url     : https://prove2.me/theorems/9b1586db-9a62-5fa6-8a46-3e7a7c4baa1e
-- title:
--   Exact semantics of the PPS recipient-set membership circuit
-- statement:
--   For every valid recipient set and canonical recipient index, the exact NAND circuit used by Construction 4.6 evaluates to a one-bit list equal to the recipient membership test.
-- source:
--   The membership circuit used for KGen in Construction 4.6 and Claim 4.10 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_61.hex_e3.Def_PPSLattice_memCircuit
import Definitions.hex_18.hex_26.Def_PPSLattice_encvec
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice

theorem memCircuit_eval_encvec (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
    (memCircuit N S).eval (encvec N i) = [decide (i ∈ S)] := by sorry

end PPSLattice
