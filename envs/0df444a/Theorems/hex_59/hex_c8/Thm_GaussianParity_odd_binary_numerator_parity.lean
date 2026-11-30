-- Prove2me | Theorems.hex_59.hex_c8.Thm_GaussianParity_odd_binary_numerator_parity
-- name    : GaussianParity.odd_binary_numerator_parity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:11.00224+00:00
-- url     : https://prove2.me/theorems/59c88b31-184b-489c-a97e-4f9fa6eb9745
-- title:
--   GaussianLattice: Odd binary numerator parity
-- statement:
--   At odd levels the converted binary numerator occupies the proper index-two lattice re ≡ im (mod 2), rather than all Gaussian integers.
--
--   Gaussian divisibility, lattice and binary-grid conversion lemmas.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianLattice.lean#L166-L169). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianLattice.lean#L166-L169 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
set_option autoImplicit true
open GaussianParity

theorem GaussianParity.odd_binary_numerator_parity (q : Nat) (z : GInt) :
    PiDvd (repeatNegI (q+1) (mulPi z)) := by sorry
