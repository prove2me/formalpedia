-- Prove2me | Theorems.hex_c2.hex_e0.Thm_PPSLattice_appendCircuitTotal_eval_and_size
-- name    : PPSLattice.appendCircuitTotal_eval_and_size
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:18:48.088745+00:00
-- url     : https://prove2.me/theorems/c2e0071e-2fe0-5783-91fd-292d5e64e804
-- title:
--   Evaluation and gate count of circuit concatenation
-- statement:
--   Let $C$ and $D$ be NAND circuits with common input $b$ of length $\ell$. The repaired concatenation evaluates to the concatenation of the individual output strings, including when an original output wire is missing. Its gate count equals the sum of the original gate counts.
-- source:
--   Original supporting formalization of Figure 1 and Claim 4.11, pp. 22–23, in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, https://eprint.iacr.org/2026/2791. The circuit assembly operation is a repair of the Prove2Me formalization and is not a separate claim in the manuscript.

import Definitions.hex_9e.hex_66.Def_PPSLattice_AppendCircuitTotal
open QAlgorithms.Complexity

namespace PPSLattice

theorem appendCircuitTotal_eval_and_size (ell : ℕ) (C D : RestrictedDec.Circuit) (input : Str) (h : input.length = ell) :
    (appendCircuitTotal ell C D).eval input = C.eval input ++ D.eval input ∧
    circSize (appendCircuitTotal ell C D) = circSize C + circSize D := by sorry

end PPSLattice
