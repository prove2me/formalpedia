-- Prove2me | Theorems.hex_97.hex_56.Thm_CoupledMinMaxHardness_Red_linVIInst_enc_injective
-- name    : CoupledMinMaxHardness.Red.linVIInst_enc_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:35:43.837893+00:00
-- url     : https://prove2.me/theorems/975690d9-40e1-5b3b-9f02-0df719065033
-- title:
--   The code of a LinVI instance determines the instance
-- statement:
--   The binary code of a LinVI instance (Problem 10) determines the instance: if two instances $(d, D, c)$ and $(d', D', c')$ have the same code, then $d = d'$, $D = D'$ and $c = c'$.
--
--   The code writes the dimension $d$, then the $d\times d$ matrix $D$ row by row and the vector $c$, each with self-delimiting binary codes of natural numbers and of rationals in lowest terms, so the code can be parsed back uniquely. The hardness and membership statements use this to identify the instance behind an answer.
--
--   **Formalization Note** The code is `LinVIInst.enc` (`encNat`, `encMat`, `encVec` of Appendix A, p. 24).
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, arXiv:2411.03248v3, Appendix A (p. 24): binary representation of rationals and instances

import Mathlib
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness.Red

/-- The binary code of a LinVI instance determines the instance. -/
theorem linVIInst_enc_injective : Function.Injective LinVIInst.enc := by sorry

end CoupledMinMaxHardness.Red
