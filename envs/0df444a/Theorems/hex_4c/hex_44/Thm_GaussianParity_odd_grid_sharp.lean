-- Prove2me | Theorems.hex_4c.hex_44.Thm_GaussianParity_odd_grid_sharp
-- name    : GaussianParity.odd_grid_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:11.00224+00:00
-- url     : https://prove2.me/theorems/4c44c233-fbce-4f90-b4f1-ce43dfa758bd
-- title:
--   GaussianLattice: Odd grid sharp
-- statement:
--   No representation on the one-bit coarser binary grid exists for the impulse coefficient at an odd π-denominator level.
--
--   Gaussian divisibility, lattice and binary-grid conversion lemmas.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianLattice.lean#L267-L274). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianLattice.lean#L267-L274 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
set_option autoImplicit true
open GaussianParity

theorem GaussianParity.odd_grid_sharp (q : Nat) :
    ¬ ∃ w : GInt, repeatPi (2*q+1) w = scale ((2 : Int)^q) ⟨1,0⟩ := by sorry
