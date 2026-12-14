-- Prove2me | Theorems.hex_6f.hex_a2.Thm_CatalyticNC2_pivot_identity
-- name    : CatalyticNC2.pivot_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:05:41.602511+00:00
-- url     : https://prove2.me/theorems/6fa26ca3-3104-539b-9f56-cf5ee9a373f9
-- title:
--   Lemma 3.1 (Pivot Identity): $T_X=A_X(Y)+A_X(Y+T_{\mathrm{child}})$
-- statement:
--   This is the Pivot Identity, which recovers a joint transition table from two evaluations of the pivot operator on masked tables.
--
--   Let $M_0,\dots,M_{w-1}$ be $W\times W$ matrices over $\mathbb{F}_2$. Let $X$ be a set of positions of size $2k+1$ with $k\ge 1$, and let $x_0,\dots,x_{2k}$ be a listing of $X$ without repetition, read cyclically. For each $j$ let $B_j=\{x_{j+1},\dots,x_{j+k}\}$, indices modulo $2k+1$. Let $Y=(Y_B)_B$ assign to every set $B$ of positions a table over $\mathbb{F}_2$ that depends only on the states at the boundary cuts of $B$. With
--
--   $$A_X(Y)=\sum_{q=0}^{2k}\bigl(Y_{B_q}\star M_{x_q}\bigr)\star Y_{B_{q+k}}$$
--
--   and $T_B$ the joint transition table of $B$,
--
--   $$T_X=A_X(Y)+A_X\bigl(Y+T\bigr),\qquad (Y+T)_B=Y_B+T_B.$$
--
--   The masks $Y_B$ stand for arbitrary contents of the catalytic tape. The identity shows that evaluating the pivot operator before and after the masks are shifted by the true child tables cancels every dependence on the masks.
--
--   **Formalization Note** The source takes the cyclic list from the Balanced-Order Lemma and assumes $X$ is a union of at most $64$ physical intervals. The statement here allows any listing of $X$ and any $X$ of odd size at least $3$; the source's setting is a special case. The matrices are fixed, so the dependence on the hidden vector $h$ is suppressed. Masks are given for every set $B$, though only the $2k+1$ child sets are read.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 6, Lemma 3.1, equation (1)

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables

namespace CatalyticNC2

theorem pivot_identity {w W : ℕ} (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (X : Finset (Fin w)) (k : ℕ) (hk : 1 ≤ k) (hcard : X.card = 2 * k + 1)
    (σ : ℕ → Fin w) (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) :
    trueTable M X =
      pivotOp M σ k Y + pivotOp M σ k (fun B => Y B + trueTable M B) := by sorry

end CatalyticNC2
