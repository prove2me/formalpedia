-- Prove2me | Theorems.hex_c0.hex_ee.Thm_GaussianParity_changed_pairing_obstruction
-- name    : GaussianParity.changed_pairing_obstruction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:10.688206+00:00
-- url     : https://prove2.me/theorems/c0ee77b3-945f-4f78-87bf-9a88641ae0e3
-- title:
--   DyadicCertificates: Changed pairing obstruction
-- statement:
--   A first admissible layer need not make a differently paired second layer admissible. Four original inputs all have the same Gaussian residue.
--
--   Exact Gaussian-integer parity and dyadic butterfly certificates.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/DyadicCertificates.lean#L126-L130). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/DyadicCertificates.lean#L126-L130 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Std
import Definitions.hex_08.hex_eb.Def_DyadicCertificates
set_option autoImplicit true
open GaussianParity

theorem GaussianParity.changed_pairing_obstruction :
    SameResidue ⟨1, 0⟩ ⟨1, 0⟩ ∧ SameResidue ⟨1, 0⟩ ⟨0, 1⟩ ∧
    ¬ SameResidue (butterfly ⟨1, 0⟩ ⟨1, 0⟩).1
       (butterfly ⟨1, 0⟩ ⟨0, 1⟩).1 := by sorry
