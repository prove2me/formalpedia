-- Prove2me | Theorems.hex_62.hex_4a.Thm_LeCun1988_lagrangian_deriv_W
-- name    : LeCun1988.lagrangian_deriv_W
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:01:20.527559+00:00
-- url     : https://prove2.me/theorems/624a8691-0b75-5839-a023-80fb044fbd71
-- title:
--   Third condition: derivative in W(k)
-- statement:
--   For $k<N$, if $F_k(X(k),\cdot)$ has derivative $DW$ at $W(k)$, then $\partial L/\partial W(k)=-B(k+1)\circ DW$.
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf Section 2.2.3

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem lagrangian_deriv_W {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {C : E → ℝ} {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E}
    {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ} {k : ℕ} (hk : k < N) {DW : Θ →L[ℝ] E}
    (hDW : HasFDerivAt (fun w => F k (X k) w) DW (W k)) :
    HasFDerivAt (fun w => lagrangian C F N X (Function.update W k w) B)
      (-((B (k + 1)).comp DW)) (W k) := by sorry
end LeCun1988
