-- Prove2me | Theorems.hex_b5.hex_51.Thm_CoupledMinMaxHardness_Red_qvi_mem
-- name    : CoupledMinMaxHardness.Red.qvi_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:05.891575+00:00
-- url     : https://prove2.me/theorems/b551ce98-9909-5104-835a-3ad82adae7c1
-- title:
--   QuasiVI is in PPAD
-- statement:
--   The search problem QuasiVI (Problem 8) is in PPAD: it is total and reduces to End-of-the-Line.
--
--   An instance gives an operator circuit $F$ that is $G$-Lipschitz on $\mathbb R^d$, circuits for an $L$-Lipschitz matrix function $A:[0,1]^d\to\mathbb R^{n\times d}$ and vector function $b:[0,1]^d\to\mathbb R^n$ with $Q(z)\ne\emptyset$ for all $z\in[0,1]^d$, an accuracy $\epsilon>0$ and a relaxation $\nu>0$; an answer is a rational $z\in Q^\nu(z)=\{z'\in[0,1]^d: A(z)z'\le b(z)+\nu\mathbf 1\}$ with
--
--   $$
--   F(z)^\top(\tilde z-z)\ge-\epsilon\qquad\text{for all }\tilde z\in Q^\nu(z).
--   $$
--
--   This is the first part of Theorem B.4.
--
--   **Formalization Note** `InPPAD` is membership in the published `QuasiStrictNE.PPAD`; QuasiVI is the encoded promise problem `quasiVI` with $b:[0,1]^d\to\mathbb R^n$.
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem B.4 (p. 27), proof in Appendix D.3 (pp. 38-43)

import Mathlib
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- QuasiVI (Problem 8) is in PPAD (Theorem B.4, first part). -/
theorem qvi_mem : InPPAD (quasiVI fun _ => True) := by sorry

end CoupledMinMaxHardness.Red
