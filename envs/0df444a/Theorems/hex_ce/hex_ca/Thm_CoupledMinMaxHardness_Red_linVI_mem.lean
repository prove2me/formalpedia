-- Prove2me | Theorems.hex_ce.hex_ca.Thm_CoupledMinMaxHardness_Red_linVI_mem
-- name    : CoupledMinMaxHardness.Red.linVI_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:33:23.049192+00:00
-- url     : https://prove2.me/theorems/ceca774d-4a94-5725-ac28-5a3ebcafd25a
-- title:
--   LinVI is in PPAD for every accuracy $\rho>0$
-- statement:
--   For every fixed accuracy $\rho>0$, the search problem LinVI (Problem 10): given $D\in[-1,1]^{d\times d}$ and $c\in[-1,1]^d$, find a rational $z\in[0,1]^d$ with
--
--   $$
--   (Dz+c)^\top(z'-z)\ge-\rho \qquad\text{for all } z'\in[0,1]^d,
--   $$
--
--   is in PPAD: it is total and reduces to End-of-the-Line.
--
--   The proof follows the membership part of Theorem 3.4: approximate fixed points of the Lipschitz map $z\mapsto\Pi_{[0,1]^d}(z-(Dz+c))$ on a fine grid are approximate VI solutions.
--
--   **Formalization Note** `InPPAD` is membership in the published `QuasiStrictNE.PPAD`.
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem 3.4, membership part, p. 44

import Mathlib
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- For every accuracy `ρ > 0`, LinVI with accuracy `ρ` is in PPAD (Theorem 3.4, membership part,
p. 44: reduction to Brouwer for `z ↦ Π_{[0,1]^d}(z − (Dz + c))`). -/
theorem linVI_mem (ρ : ℝ) (hρ : 0 < ρ) : InPPAD (linVI ρ) := by sorry

end CoupledMinMaxHardness.Red
