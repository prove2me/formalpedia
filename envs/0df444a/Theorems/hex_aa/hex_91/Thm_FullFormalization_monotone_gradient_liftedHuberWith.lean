-- Prove2me | Theorems.hex_aa.hex_91.Thm_FullFormalization_monotone_gradient_liftedHuberWith
-- name    : FullFormalization.monotone_gradient_liftedHuberWith
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T06:51:32.266986+00:00
-- url     : https://prove2.me/theorems/aa914807-3388-474f-b41a-9bdb5bcf0c05
-- title:
--   Monotonicity of the gradient of the lifted Huber function
-- statement:
--   Let $c > 0$ be a cutoff and let $u$ be a unit vector ($\|u\| = 1$) in a real inner product space $E$. For the lifted Huber function
--   $$ f_{c,u}(z) \;=\; H_c\bigl(\langle u, z\rangle - 1\bigr) \;+\; \tfrac12\,\bigl\| z - \langle u, z\rangle\, u \bigr\|^{2}, $$
--   where $H_c(t) = t^2/2$ for $|t| \le c$ and $H_c(t) = c\,|t| - c^2/2$ for $|t| \ge c$ is the one-dimensional Huber function (25.2), the gradient is monotone:
--   $$ 0 \;\le\; \bigl\langle \nabla f_{c,u}(a) - \nabla f_{c,u}(b),\; a - b \bigr\rangle \qquad \text{for all } a, b \in E, $$
--   with $\nabla$ the gradient and $\langle\cdot,\cdot\rangle$ the inner product of $E$. Monotonicity of the gradient is the criterion by which the source concludes in (26.3) that $f_{c,u}$ is convex.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §26, eq. (26.1)-(26.3) (the convexity conclusion of (26.3)); Lean: FullFormalization.LiftedHuber lines 470-514

-- Generated from F:/20261008/FullFormalization\FullFormalization\LiftedHuber.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.LiftedHuber

  Source sections 25-26: the *common extremal function* of Theorem B.

  Fix `d j = j (j+7) / 8` (4.1) and a unit vector `u`.  With

      c = 1 / (2 d_N + 1)                                           (25.1)
      H_c(t) = t^2/2  for |t| ≤ c,   c |t| - c^2/2  for |t| ≥ c     (25.2)

  the source defines

      f_N(z) = H_c(⟪u,z⟫ - 1) + (1/2) ‖z - ⟪u,z⟫ u‖²                (25.3)

  Section 26 then records:

  * (26.1) the orthogonal decomposition `z = t u + w`, `w ⊥ u`, along which
    `f_N(z) = H_c(t - 1) + (1/2)‖w‖²`;
  * (26.2) the unique minimiser `z* = u`, `f_N* = 0`, `‖z*‖ = 1`;
  * (26.3) the gradient `∇f_N(z) = clip(⟪u,z⟫-1, -c, c) u + (z - ⟪u,z⟫ u)`,
    whose two summands live in the orthogonal subspaces `span u` and `u^⊥` and
    are each 1-Lipschitz, whence `f_N` is convex, differentiable and globally
    1-smooth;
  * (26.4)-(26.6) the linear-branch formulas on `t ≤ 1 - c`.

  Everything below is proved, nothing is postulated.  The single genuinely
  analytic point is `hasDerivAt_Hc`: the Huber function is differentiable
  everywhere, including at the two kinks `t = ±c`, where the quadratic and
  linear branches paste together smoothly.  Those two points are handled by
  gluing the one-sided derivatives with `HasDerivWithinAt.union`.
-/

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Definitions.hex_3d.hex_76.Def_Certificate
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_e7.hex_6c.Def_LiftedHuber
import Theorems.hex_46.hex_96.Thm_FullFormalization_Hc_of_abs_le
import Theorems.hex_2a.hex_d9.Thm_FullFormalization_Hc_of_le_abs
import Theorems.hex_82.hex_9b.Thm_FullFormalization_clip_eq_max
import Theorems.hex_a0.hex_3c.Thm_FullFormalization_clip_le_left
import Theorems.hex_f2.hex_a6.Thm_FullFormalization_clip_neg
import Theorems.hex_16.hex_f3.Thm_FullFormalization_clip_pos
import Theorems.hex_a0.hex_02.Thm_FullFormalization_clip_self
import Theorems.hex_65.hex_14.Thm_FullFormalization_gradient_liftedHuberWith
import Theorems.hex_f6.hex_f1.Thm_FullFormalization_hasDerivAt_Hc
import Theorems.hex_fb.hex_fb.Thm_FullFormalization_hasFDerivAt_Hc_inner
import Theorems.hex_da.hex_da.Thm_FullFormalization_hasFDerivAt_half_norm_sq
import Theorems.hex_b2.hex_70.Thm_FullFormalization_hasFDerivAt_liftedHuberWith
import Theorems.hex_9c.hex_dd.Thm_FullFormalization_hasFDerivAt_orthProj
import Theorems.hex_cd.hex_e7.Thm_FullFormalization_inner_orthProj
import Theorems.hex_9e.hex_d9.Thm_FullFormalization_inner_orthProj_left
import Theorems.hex_50.hex_08.Thm_FullFormalization_inner_u_self
import Theorems.hex_e1.hex_47.Thm_FullFormalization_monotone_clip
import Theorems.hex_27.hex_3b.Thm_FullFormalization_orthProjL_apply

open scoped Gradient RealInnerProductSpace Topology
open Set
open InnerProductSpace

set_option linter.unusedSectionVars false

namespace FullFormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The clipping map of (26.3) -/

















/-! ### The Huber function (25.2) -/













/-! ### Differentiability of the Huber function

The only non-elementary point is `|t| = c`, where the branch is a smooth paste
of `t²/2` and `c|t| - c²/2`: on `Iic c` the function agrees with `t²/2` near
`c`, on `Ici c` it agrees with `c t - c²/2`, and both one-sided derivatives at
`c` equal `c`.  The two one-sided statements are glued with
`HasDerivWithinAt.union`. -/







/-! ### Orthogonal decomposition in the direction `u` -/

















/-! ### The gradient of `H_c(⟪u,·⟫ - 1)` -/



/-! ### The gradient of `(1/2)‖z - ⟪u,z⟫ u‖²` -/



/-! ### The lifted Huber function (25.3) -/











/-! ### The gradient (26.3) -/







/-! ### Convexity, via monotonicity of the gradient -/







/-! ### The gradient is globally 1-Lipschitz

The first summand of (26.3) lies in `span u`, the second in `u^⊥`; the two
components of `a - b` decompose the same way, so Pythagoras reduces the claim to
the 1-Lipschitzness of the clipping. -/



/-! ### The minimum of the lifted Huber function (26.2) -/







/-! ### The linear branch (26.4)-(26.6) -/





/-! ### The source's cutoff, and the specialization to `liftedHuber` -/





























end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace Topology
open Set
open InnerProductSpace
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem FullFormalization.monotone_gradient_liftedHuberWith (c : ℝ) (hc : 0 < c) (u : E) (hu : ‖u‖ = 1) :
    ∀ a b : E, 0 ≤ ⟪∇ (liftedHuberWith c u) a - ∇ (liftedHuberWith c u) b, a - b⟫ := by sorry
