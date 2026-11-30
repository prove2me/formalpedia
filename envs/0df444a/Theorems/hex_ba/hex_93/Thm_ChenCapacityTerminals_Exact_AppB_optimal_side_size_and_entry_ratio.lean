-- Prove2me | Theorems.hex_ba.hex_93.Thm_ChenCapacityTerminals_Exact_AppB_optimal_side_size_and_entry_ratio
-- name    : ChenCapacityTerminals.Exact.AppB.optimal_side_size_and_entry_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:20.536483+00:00
-- url     : https://prove2.me/theorems/ba938982-0768-54a1-9460-1f127757a919
-- title:
--   Proposition B.1 counts: $|X|=2d((h+1)d-2)$, $f(X)=2k=L$, and guide entries over $f(X)/\tau$ equal $(h+1)/2$
-- statement:
--   This records the counts behind Proposition B.1 of the source (Appendix B). The proposition says the unique minimum sink side $X$ has
--   $$|X|=2d\bigl((h+1)d-2\bigr)=\Theta(d^2\log n),$$
--   and that "In each case the actual guide has exactly $2d(h+1)$ entries into $X$." The proof adds: "Let $X$ consist of the seeds, the blocks $W_i$ and all leaves attached to seeds and blocks. Only the $k$ arcs $q\to x$ enter $X$, of total capacity $2k=L$", and "The ratio of guide entries to $f(X)/\tau$ is exactly $(h+1)/2$." Here $k=2d$ copies are used, $L=4d$, and $\tau=L/(4d)=1$.
--
--   Let $d\ge3$ and $h\ge0$, and let $w_1,\dots,w_h\le d$ be the block sizes $|W_i|$. Each copy's part of $X$ consists of:
--   - the seed $x$ with its $d-3$ leaves;
--   - for each $i$, the block $W_i$ with its $d-w_i$ attached leaves.
--
--   With $k=2d$ and $L=4d$:
--   1. the total size is
--   $$
--   k\Bigl((1+(d-3))+\sum_{i=1}^{h}\bigl(w_i+(d-w_i)\bigr)\Bigr)=2d\bigl((h+1)d-2\bigr);
--   $$
--   2. the $k$ entering arcs of capacity two give $f(X)=2k=L$;
--   3. $\tau=L/(4d)=1$;
--   4. the $2d(h+1)$ guide entries satisfy
--   $$
--   \frac{2d(h+1)}{f(X)/\tau}=\frac{h+1}{2}.
--   $$
--
--   **Formalization Note.** The statement is the arithmetic of these counts. The block sizes are arbitrary values $w_i\le d$, indexed from $0$ to $h-1$ in Lean.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, Proposition B.1 (p. 14: '|X| = 2d((h + 1)d - 2)', 'the actual guide has exactly 2d(h+1) entries into X') and its proof (p. 15: 'Only the k arcs q -> x enter X, of total capacity 2k = L'; 'The ratio of guide entries to f(X)/tau is exactly (h+1)/2').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.AppB

theorem optimal_side_size_and_entry_ratio (d h : ℕ) (hd : 3 ≤ d) (w : ℕ → ℕ) (hw : ∀ i, w i ≤ d) :
    let k : ℕ := 2 * d
    let L : ℕ := 4 * d
    -- X, per copy: the seed x with its d - 3 leaves, and each block W_i with its d - w_i leaves;
    -- over the k copies, |X| = 2d((h + 1)d - 2)
    k * ((1 + (d - 3)) + ((range h).sum fun i => w i + (d - w i))) = 2 * d * ((h + 1) * d - 2) ∧
    -- only the k arcs q → x, of capacity two, enter X: f(X) = 2k = L
    k * 2 = L ∧
    -- τ = L / (4d) = 1, and the 2d(h + 1) guide entries into X are (h + 1)/2 times f(X)/τ
    ((L : ℚ) / (4 * d) = 1) ∧
    ((2 * d * (h + 1) : ℕ) : ℚ) / ((L : ℚ) / ((L : ℚ) / (4 * d))) = ((h : ℚ) + 1) / 2 := by sorry

end ChenCapacityTerminals.Exact.AppB
