-- Prove2me | Theorems.hex_53.hex_56.Thm_PPSLattice_tgLaw_rounding_stable
-- name    : PPSLattice.tgLaw_rounding_stable
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:31:24.108524+00:00
-- url     : https://prove2.me/theorems/5356bbbb-0b45-5b52-a381-8710b1682af1
-- title:
--   Guarded tag rounding remains stable under bounded signed errors
-- statement:
--   When q exceeds the total guard-width bound, every tag in the support of the published guarded law rounds to the same bit after any integer perturbation of magnitude at most B.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Definition of the guarded tag in Construction 4.6 and the correctness analysis.

import Definitions.hex_07.hex_2f.Def_PPSLattice_round2
import Mathlib
import Definitions.hex_7f.hex_28.Def_PPSLattice_tgLaw
import Definitions.hex_af.hex_4c.Def_PPSLattice_uniformZq

open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

theorem tgLaw_rounding_stable {q B : ℕ} [NeZero q] (hq : 4*B+2 < q) (z : ZMod q)
    (hz : z ∈ (tgLaw q B).support) (δ : ℤ) (hδ : |δ| ≤ (B : ℤ)) :
    round2 (z + (δ : ZMod q)) = round2 z := by sorry

end PPSLattice
