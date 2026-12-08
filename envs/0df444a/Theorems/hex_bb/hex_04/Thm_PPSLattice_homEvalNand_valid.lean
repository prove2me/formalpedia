-- Prove2me | Theorems.hex_bb.hex_04.Thm_PPSLattice_homEvalNand_valid
-- name    : PPSLattice.homEvalNand_valid
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:22:59.696269+00:00
-- url     : https://prove2.me/theorems/bb04ffd5-4173-58d8-babf-9bd3866bd294
-- title:
--   Algebraic correctness and depth bound for the NAND gadget evaluator
-- statement:
--   Fix a prime $q$, dimensions $n,m,\ell$ with $m\ge n\lceil\log_2 q\rceil$, a matrix $B\in\mathbb{Z}_q^{n\times\ell m}$, a single-output NAND circuit $f$, and an input $x\in\{0,1\}^{\ell}$. Let $B_f$ and $H_{f,x}$ be the image and witness returned by the straight-line gadget evaluator. If $d$ is the depth of the selected output in the published NAND circuit model, then
--   $$
--   (B-x^\top\otimes G)H_{f,x}=B_f-f(x)G
--   \qquad\text{and}\qquad
--   \lVert H_{f,x}\rVert_{\infty}\le m^{2(d+1)}.
--   $$
--   The norm is the maximum absolute value of the centered representatives of the entries, with value zero for an empty matrix.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission (manuscript sha256 7f9c493f…), §3.1, Homomorphic Computation, properties (1)–(2), pp.16–17. Properties (1) and (2) for the explicit NAND evaluator.

import Definitions.hex_c9.hex_42.Def_PPSLattice_HomEvalNand
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid

theorem PPSLattice.homEvalNand_valid : PPSLattice.homEvalNand.Valid 2 := by sorry
