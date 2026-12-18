-- Prove2me | Theorems.hex_5b.hex_8f.Thm_CoupledMinMaxHardness_Red_hub_reduces_qvi
-- name    : CoupledMinMaxHardness.Red.hub_reduces_qvi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:19.396676+00:00
-- url     : https://prove2.me/theorems/5b8fb02e-742e-56f8-a440-9d3895adb2fc
-- title:
--   The LinVI hub reduces to monotone QuasiVI with linear constraints
-- statement:
--   The LinVI hub reduces in polynomial time to QuasiVI (Problem 8) restricted to instances whose operator $F$ is monotone on $\mathbb R^{d}$ and whose constraints are linear ($A(\cdot)$ constant and $b(\cdot)$ affine on the cube).
--
--   From a hub instance $(D,c)$ of dimension $d$ the reduction builds the QuasiVI instance in dimension $2d$ with variables $z=(u,w)$, the imitation-gadget operator and correspondence
--
--   $$
--   F(u,w) = (Dw+c,\; -D^\top u), \qquad Q(\tilde u,\tilde w) = [0,1]^d \times \{\tilde u\},
--   $$
--
--   (written as $w - \tilde u \le 0$, $\tilde u - w \le 0$), accuracy $\epsilon = 10^{-3}$ and relaxation $\nu = 10^{-3}$. The operator is monotone because its linear part is skew-symmetric. If $(u,w)$ solves the QuasiVI, then $\|w-u\|_\infty\le\nu$ and $(Dw+c)^\top(u'-u)\ge-\epsilon$ for all $u'\in[0,1]^d$, so $u$ answers the hub instance.
--
--   With the PPAD-hardness of the hub this gives Corollary 3.3.
--
--   **Formalization Note** Search problems, reductions and PPAD are the published `TetrisHard.Rows.SearchProblem`, `CardinalMatching.SearchReduces` and `QuasiStrictNE.PPAD`; `linVIHub` is the published hub problem (LinVI at accuracy $1/288$ against single-coordinate deviations with $\|D\|_1,\|D\|_\infty\le 1$, $d\ge1$).
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Section 3.1 (imitation gadgets, pp. 15-16), Corollary 3.3 (p. 14)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_8f.hex_d2.Def_CoupledMinMaxHardness_Hub

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- The LinVI hub reduces to QuasiVI with a monotone operator and linear constraints (the
imitation gadget `F(u, w) = (Dw + c, −Dᵀu)`, `Q(ũ, w̃) = [0,1]^d × {ũ}`). -/
theorem hub_reduces_qvi :
    CardinalMatching.SearchReduces linVIHub
      (quasiVI fun I => I.toFun.Monotone ∧ I.toFun.LinearConstraints) := by sorry

end CoupledMinMaxHardness.Red
