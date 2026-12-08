-- Prove2me | Theorems.hex_50.hex_e0.Thm_PPSLattice_uniform_hardwired_compiler
-- name    : PPSLattice.uniform_hardwired_compiler
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:57:27.393185+00:00
-- url     : https://prove2.me/theorems/50e0c2fb-6995-5e48-bf7d-c5a179031b39
-- title:
--   Uniform NAND circuits for polynomial-time programs with hardwired prefixes
-- statement:
--   Fix a polynomial-time Boolean-stack program and polynomial-time maps producing a fixed input prefix, a live-input clock word and an output clock word from the hardwired data. A single polynomial-time compiler maps the hardwired data to a NAND circuit. Its gate count is bounded by one fixed power of the sum of the three lengths plus two. On a live input of the specified length, whenever the program output has the specified length, the circuit emits that output exactly.
-- source:
--   Uniform circuit compiler for Figure 1 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Claim 4.11, pp. 22–23.

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_89.hex_d7.Def_RestrictedDec_Circuit
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice

theorem uniform_hardwired_compiler (F fixed live output : Str → Str)
    (P : PolyProgram id id F) (hp : Poly fixed) (hl : Poly live) (ho : Poly output) :
    ∃ K : Str → RestrictedDec.Circuit, PolyTimeComputable (fun w => (K w).code) ∧
      ∃ c : ℕ, ∀ w : Str,
        (K w).gates.length ≤ ((fixed w).length + (live w).length + (output w).length + 2) ^ c ∧
        ∀ b : Str, b.length = (live w).length → (F (fixed w ++ b)).length = (output w).length →
          (K w).eval b = F (fixed w ++ b) := by sorry

end PPSLattice
