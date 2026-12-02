-- Prove2me | Theorems.hex_c2.hex_c8.Thm_LeCun1988_backprop_chain
-- name    : LeCun1988.backprop_chain
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:59:55.70533+00:00
-- url     : https://prove2.me/theorems/c2c81401-ab27-5f0a-ae97-e275bdbb028e
-- title:
--   Chain rule behind back-propagation
-- statement:
--   Let $X=$ forward pass of $X(j+1)=F_j(X(j),W(j))$ from $x_0$. If $C$ has derivative $g$ at $X(N)$, $F_j$ has $x$-derivative $DX_j$ at $X(j)$ for $k<j<N$ and $F_k$ has $w$-derivative $DW$ at $W(k)$, and covectors satisfy $B(N)=-g$ and $B(j)=B(j+1)\circ DX_j$ for $k<j<N$, then $W(k)\mapsto C(X(N))$ has derivative $-B(k+1)\circ DW$ at $W(k)$.
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf Section 2.2

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem backprop_chain {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {F : ℕ → E → Θ → E} {x0 : E} {W : ℕ → Θ} {C : E → ℝ} {N k : ℕ}
    (hk : k < N) {DX : ℕ → E →L[ℝ] E} {DW : Θ →L[ℝ] E} {g : E →L[ℝ] ℝ}
    (hDX : ∀ j, k < j → j < N → HasFDerivAt (fun x => F j x (W j)) (DX j) (forward F x0 W j))
    (hDW : HasFDerivAt (fun w => F k (forward F x0 W k) w) DW (W k))
    (hC : HasFDerivAt C g (forward F x0 W N))
    {B : ℕ → E →L[ℝ] ℝ} (hBN : B N = -g)
    (hB : ∀ j, k < j → j < N → B j = (B (j + 1)).comp (DX j)) :
    HasFDerivAt (fun v => C (forward F x0 (Function.update W k v) N))
      (-((B (k + 1)).comp DW)) (W k) := by sorry
end LeCun1988
