-- Prove2me | Theorems.hex_5f.hex_e3.Thm_GaussianSynthesis_rawC_inverse_exact
-- name    : GaussianSynthesis.rawC_inverse_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:11.272597+00:00
-- url     : https://prove2.me/theorems/5fe344b2-eaf7-45be-9a3b-8a3f0f4347b5
-- title:
--   GaussianScalarCircuits: Raw C inverse exact
-- statement:
--   Canonical Gaussian arithmetic, scalar circuit normalization and exact refinement lemmas.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianScalarCircuits.lean#L405-L409). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianScalarCircuits.lean#L405-L409 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
set_option autoImplicit true
open GaussianSynthesis
open GaussianParity

theorem GaussianSynthesis.rawC_inverse_exact (u v : GInt) (e : Nat) :
    SameValue (packedLeft (rawCInverse (rawC u v e))) ⟨u,e⟩ ∧
    SameValue (packedRight (rawCInverse (rawC u v e))) ⟨v,e⟩ := by sorry
