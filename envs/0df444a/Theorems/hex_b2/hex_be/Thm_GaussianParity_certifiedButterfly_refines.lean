-- Prove2me | Theorems.hex_b2.hex_be.Thm_GaussianParity_certifiedButterfly_refines
-- name    : GaussianParity.certifiedButterfly_refines
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:10.688206+00:00
-- url     : https://prove2.me/theorems/b2bef535-16bf-4a87-bc0f-de3cbf9a1eaa
-- title:
--   DyadicCertificates: Certified Butterfly refines
-- statement:
--   Exact Gaussian-integer parity and dyadic butterfly certificates.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/DyadicCertificates.lean#L219-L229). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/DyadicCertificates.lean#L219-L229 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Std
import Definitions.hex_08.hex_eb.Def_DyadicCertificates
set_option autoImplicit true
open GaussianParity

theorem GaussianParity.certifiedButterfly_refines (u v : GInt) (e : Nat) :
    let p := certifiedButterfly u v e
    SameValue ⟨p.left, p.exponent⟩ ⟨numeratorLeft u v, e + 1⟩ ∧
    SameValue ⟨p.right, p.exponent⟩ ⟨numeratorRight u v, e + 1⟩ := by sorry
