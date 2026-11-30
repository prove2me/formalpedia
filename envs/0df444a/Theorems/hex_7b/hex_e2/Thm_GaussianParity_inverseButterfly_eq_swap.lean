-- Prove2me | Theorems.hex_7b.hex_e2.Thm_GaussianParity_inverseButterfly_eq_swap
-- name    : GaussianParity.inverseButterfly_eq_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:10.688206+00:00
-- url     : https://prove2.me/theorems/7be2bcc6-9863-49db-b052-e5309c2138d7
-- title:
--   DyadicCertificates: Inverse Butterfly eq swap
-- statement:
--   The inverse wrapper -i Z C Z equals X C on admissible pairs.
--
--   Exact Gaussian-integer parity and dyadic butterfly certificates.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/DyadicCertificates.lean#L243-L247). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/DyadicCertificates.lean#L243-L247 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Std
import Definitions.hex_08.hex_eb.Def_DyadicCertificates
set_option autoImplicit true
open GaussianParity

theorem GaussianParity.inverseButterfly_eq_swap (u v : GInt) (h : SameResidue u v) :
    inverseButterfly u v = ((butterfly u v).2, (butterfly u v).1) := by sorry
