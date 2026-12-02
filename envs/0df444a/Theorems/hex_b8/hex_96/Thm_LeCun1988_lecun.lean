-- Prove2me | Theorems.hex_b8.hex_96.Thm_LeCun1988_lecun
-- name    : LeCun1988.lecun
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:02:08.392285+00:00
-- url     : https://prove2.me/theorems/b8962ee1-17df-5353-963b-036a7ac8af56
-- title:
--   LeCun: back-propagation is the Lagrangian stationarity
-- statement:
--   On the forward trajectory $X$ from $x_0$, suppose $C$ has derivative $g$ at $X(N)$, $F_j$ has $x$-derivative $DX_j$ at $X(j)$ for $1\le j<N$, and $F_k$ has $w$-derivative $DW$ at $W(k)$. If the multipliers make $L$ stationary in every state, $g+B(N)=0$ and $B(j)-B(j+1)\circ DX_j=0$ for $1\le j<N$, then the training error $W(k)\mapsto C(X(N))$ has derivative $-B(k+1)\circ DW=\partial L/\partial W(k)$.
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf Section 2.2 and summary 2.2.4

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem lecun {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {C : E → ℝ} {F : ℕ → E → Θ → E} {x0 : E} {W : ℕ → Θ} {N k : ℕ} (hk : k < N)
    {DX : ℕ → E →L[ℝ] E} {DW : Θ →L[ℝ] E} {g : E →L[ℝ] ℝ}
    (hDX : ∀ j, 1 ≤ j → j < N → HasFDerivAt (fun x => F j x (W j)) (DX j) (forward F x0 W j))
    (hDW : HasFDerivAt (fun w => F k (forward F x0 W k) w) DW (W k))
    (hC : HasFDerivAt C g (forward F x0 W N)) {B : ℕ → E →L[ℝ] ℝ}
    (hN : g + B N = 0) (hX : ∀ j, 1 ≤ j → j < N → B j - (B (j + 1)).comp (DX j) = 0) :
    HasFDerivAt (fun v => C (forward F x0 (Function.update W k v) N))
      (-((B (k + 1)).comp DW)) (W k) := by sorry
end LeCun1988
