-- Prove2me | Theorems.hex_62.hex_6d.Thm_GPhNGIDiffusion_EMError_dieker_gao_cqlf
-- name    : GPhNGIDiffusion.EMError.dieker_gao_cqlf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:29:29.515903+00:00
-- url     : https://prove2.me/theorems/626de636-63db-58e8-9c24-069077ef769e
-- title:
--   Dieker–Gao Theorem 1: a common quadratic Lyapunov function for $(-R,-(I-pe')R)$
-- statement:
--   Let $R=(I-P')\operatorname{diag}(v)$ be the matrix of the model, $p$ the initial phase distribution and $e=(1,\dots,1)'$. There exists a **common quadratic Lyapunov function** for the pair of matrices $(-R,\,-(I-pe')R)$: a positive definite matrix $\tilde Q$ such that
--   $$
--   \tilde Q(-R)+(-R)'\tilde Q<0,\qquad \tilde Q\big(-(I-pe')R\big)+\big(-R'(I-ep')\big)\tilde Q\le 0 .
--   $$
--   Here $A<0$ means negative definite and $A\le 0$ negative semidefinite. Since $-(I-pe')R$ is singular (it annihilates $R^{-1}p$), only a non-strict inequality is possible for the second matrix.
--
--   The quadratic form $y\mapsto y'\tilde Qy$ decreases along both linear flows $\dot y=-Ry$ and $\dot y=-(I-pe')Ry$, which are the two linear pieces of the drift of the piecewise Ornstein–Uhlenbeck limit of the $G/Ph/n+GI$ queue. It is the matrix used to build the Lyapunov function (A.4) of the source.
--
--   **Formalization Note** The two conditions are stated as positive definiteness of $\tilde QR+R'\tilde Q$ and positive semidefiniteness of $\tilde Q(I-pe')R+R'(I-ep')\tilde Q$; `Matrix.of (fun i _ => p i)` is the matrix $pe'$.
-- source:
--   Dieker & Gao, Positive recurrence of piecewise Ornstein-Uhlenbeck processes and common quadratic Lyapunov functions, Ann. Appl. Probab. 23(4) 2013, arXiv:1107.2873v3, Theorem 1 (p. 10) and (5.22)-(5.23) (p. 16); used in Jin-Pang-Xu-Xu arXiv:2209.07361v1, Appendix A, p. 23

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov

open Matrix

namespace GPhNGIDiffusion.EMError

/-- Dieker–Gao, Theorem 1 (second pair), as used in (A.4) of the source: there is a common quadratic
Lyapunov function for the pair `(−R, −(I − pe′)R)`, i.e. a positive definite `Q` with
`Q(−R) + (−R)′Q < 0` and `Q(−(I − pe′)R) + (−R′(I − ep′))Q ≤ 0`. -/
theorem dieker_gao_cqlf {d : ℕ} (M : Model d) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosDef ∧ (Q * M.R + M.Rᵀ * Q).PosDef ∧
      (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef := by sorry

end GPhNGIDiffusion.EMError
