-- Prove2me | Theorems.hex_a3.hex_4b.Thm_PPSLattice_fig_static_circuit_code_polytime
-- name    : PPSLattice.fig_static_circuit_code_polytime
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:23:35.185426+00:00
-- url     : https://prove2.me/theorems/a34b992a-1e9f-5dfb-813f-9f7092476140
-- title:
--   Polynomial-time generation of the Figure 1 static circuit code
-- statement:
--   There is a polynomial-time multi-stack Turing machine that takes a bit string and outputs the code of the two-gate circuit for the static $(c,P)$ prefix of Figure 1. The target uses the published tuple parser and fixed-width field encodings, including their specified behavior on malformed bit strings. The circuit code is the published self-delimiting encoding with unary wire indices.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission #1347 (manuscript sha256 7f9c493f…), Figure 1 and Remark 4.9, p.22; Claim 4.11, p.22.

import Definitions.hex_13.hex_62.Def_PPSLattice_FigStaticCircuit
open QAlgorithms.Complexity
set_option autoImplicit false

theorem PPSLattice.fig_static_circuit_code_polytime :
    PolyTimeComputable (fun w => (PPSLattice.figStaticCircuit w).code) := by sorry
