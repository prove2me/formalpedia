-- Prove2me | Theorems.hex_6e.hex_aa.Thm_DepthOneCSS_twisted_tess
-- name    : DepthOneCSS.twisted_tess
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:26.385717+00:00
-- url     : https://prove2.me/theorems/6eaae71a-2398-53d9-bf67-323464039d46
-- title:
--   Twisted tesseract — the tesseract is cube ⊗ dual cube with $M=I$; a twist from one vertex gives a $[[16,6,4,8,2]]$ code with the same Z checks
-- statement:
--   The cube $[[8,3,2]]$ ($S_X$ spanned by all eight vertices, $S_Z=RM(1,3)$) has $(d_X,d_Z)=(4,2)$, and coupling it to the cube with X and Z exchanged coordinate by coordinate ($M=I$, $N=0$; seed vertex $v$ at $(v,0)$, its kernel partner at $(v,1)$) gives exactly the tesseract. For any two distinct seed vertices $a\neq b$, adding the twist $\mathrm{CNOT}(a\to a')\mathrm{CNOT}(a\to b')$ ($a',b'$ the kernel partners) leaves the Z checks unchanged, changes the X checks, and gives a valid CSS code with $k=6$, $d=4$, a generating set of X and Z checks of weight at most eight, and sets $F_i$ of two qubits: a $[[16,6,4,8,2]]$ code.
--
--   Differences from the source:
--   - generalization: the twist CNOT(1 → 9) CNOT(1 → 10) for the vertex numbering of Fig. 3(c) → the twist CNOT(a → a') CNOT(a → b') for every pair of distinct seed vertices a ≠ b; reason: Fig. 3(c) does not fix which vertices are 1 and 2; the paper's pair is one instance (checked for all pairs in audit/planning_checks/twisted_tesseract.py)
--   - reading: 'a second inequivalent [[16,6,4,8,2]] code' → Wt = 8 as a generating set of weight ≤ 8, ℓ = 2 as |F_i| = 2; 'inequivalent' is not formalized; reason: the paper never defines code equivalence; the BRIEF plans no inequivalence clause
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
-- source:
--   arXiv:2610.06730v1, Twisted tesseract (Section IV E, PDF 9), p. 9

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Twisted tesseract (Sec. IV E, p. 9; Sec. II, p. 3). The cube `[[8,3,2]]` has
`(d_X, d_Z) = (4, 2)`; the tesseract is the coupling of the cube seed (`S_X` spanned by all eight
vertices, `S_Z = RM(1,3)`) to the cube with X and Z exchanged, coordinate by coordinate (`M = I`,
`N = 0`). For any two distinct seed vertices `a ≠ b` (the paper's vertices `1` and `2`, kernel
partners `9` and `10`), adding the twist `CNOT(a → a') CNOT(a → b')` before the coupling changes
only the X checks and gives a `[[16, 6, 4]]` code with a generating set of checks of weight at most
eight and gate width two (`|F_i| = 2`), i.e. a `[[16,6,4,8,2]]` code. -/
theorem twisted_tess :
    cubeSeed.dX = 4 ∧ cubeSeed.dZ = 2 ∧
    toTesseract (coupledCode cubeSeed dualCubeKernel 1 0) = tesseract ∧
    ∀ a b : CVert, a ≠ b →
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ =
          (coupledCode cubeSeed dualCubeKernel 1 0).SZ ∧
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX ≠
          (coupledCode cubeSeed dualCubeKernel 1 0).SX ∧
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).IsValid ∧
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).numLogical = 6 ∧
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).dist = 4 ∧
      (∃ GX GZ : Finset (BVec (CVert ⊕ CVert)),
        Submodule.span (ZMod 2) (GX : Set (BVec (CVert ⊕ CVert))) =
            (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX ∧
        Submodule.span (ZMod 2) (GZ : Set (BVec (CVert ⊕ CVert))) =
            (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ ∧
        ∀ g ∈ GX ∪ GZ, wt g ≤ 8) ∧
      ∀ i : CVert, (setF (1 : Matrix CVert CVert (ZMod 2)) i).card = 2 := by sorry

end DepthOneCSS
