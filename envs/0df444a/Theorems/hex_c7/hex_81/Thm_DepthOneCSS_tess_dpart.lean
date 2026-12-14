-- Prove2me | Theorems.hex_c7.hex_81.Thm_DepthOneCSS_tess_dpart
-- name    : DepthOneCSS.tess_dpart
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:28.438952+00:00
-- url     : https://prove2.me/theorems/c781f261-275b-59c9-8143-e1b5f43f67c8
-- title:
--   Tesseract partition distances — every pair layer has $d_{\mathrm{part}}=2$, $H^{\otimes16}$ and $\mathrm{CNOT}^{\otimes16}$ have $d_{\mathrm{part}}=d=4$
-- statement:
--   The four pair layers of the tesseract (Fig. 2) — the non-Clifford layer on the eight joining pairs, the SWAP layer on the joining pairs with $x_1=1$, the S–CZ layer and the $\sqrt X$–CZ$_X$ layer (pairs transcribed from the figure) — each have $d_{\mathrm{part}}=2$. The partition into single qubits (the layer $H^{\otimes16}$) has $d_{\mathrm{part}}=d=4$, and bitwise $\mathrm{CNOT}^{\otimes16}$ between two tesseract blocks, whose parts hold one qubit of each block, has $d_{\mathrm{part}}=4$.
--
--   Differences from the source:
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - encoding: the pair layers of Fig. 2 (drawn only) → tessSwapPartition, tessSCZPairs, tessSXPairs transcribed from the vector drawing of p. 3 (columns 000, 001, 101, 010, 100, 011, 111, 110; upper row x₄ = 0); reason: the Clifford partitions exist only in the figure; transcription recorded in MODERATION_NOTES.md
-- source:
--   arXiv:2610.06730v1, Tesseract partition distances (Appendix A 4, PDF 16), p. 16

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Tesseract partition distances (Appendix A 4, p. 16; layers of Fig. 2, p. 3). Every pair layer
of the tesseract — the non-Clifford layer on the joining pairs, the SWAP layer, the S–CZ layer and
the `√X`–CZ_X layer — has `d_part = 2`, while `H^{⊗16}` (single-qubit parts) and bitwise
`CNOT^{⊗16}` between two blocks (parts holding one qubit of each block) have `d_part = d = 4`. -/
theorem tess_dpart :
    tesseract.partDist tessTPartition = 2 ∧
    tesseract.partDist tessSwapPartition = 2 ∧
    tesseract.partDist (pairPartition tessSCZPairs) = 2 ∧
    tesseract.partDist (pairPartition tessSXPairs) = 2 ∧
    tesseract.partDist id = 4 ∧ tesseract.dist = 4 ∧
    (tesseract.prod tesseract).partDist blockPairPart = 4 := by sorry

end DepthOneCSS
